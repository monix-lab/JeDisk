/* 
 * JeDisk - sistema de arquivos com alocação indexada e bitmap de blocos livres.
 *
 * Compilar:  gcc -O2 -Wall -o jedisk jedisk.c
 *
 * Uso:
 *   jedisk <disco> format <total_setores>   formata a partição
 *   jedisk <disco> put <arquivo> [nome]     copia arquivo do host para o JeDisk
 *   jedisk <disco> get <nome> <destino>     copia arquivo do JeDisk para o host
 *   jedisk <disco> ls                       lista os arquivos
 *   jedisk <disco> rm <nome>                remove um arquivo
 *
 * <disco> pode ser um arquivo-imagem ou um dispositivo (ex.: /dev/sdb1).
 * Inteiros são não-sinalizados e little-endian (gravados byte a byte).
 */
#define _FILE_OFFSET_BITS 64
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

/* ---------- Parâmetros fixos ---------- */
#define TAM_SETOR        512
#define SET_POR_BLOCO    8
#define TAM_BLOCO        (TAM_SETOR * SET_POR_BLOCO)      /* 4096 */
#define SETORES_RESERV   8
#define TAM_ENTRADA      64
#define ENTR_POR_BLOCO   (TAM_BLOCO / TAM_ENTRADA)        /* 64 */
#define PTRS_POR_INDICE  (TAM_BLOCO / 4)                  /* 1024 */
#define MAX_NOME         49
#define MAX_BLOCOS_DADOS 1024
#define MAX_TAMANHO      ((uint32_t)MAX_BLOCOS_DADOS * TAM_BLOCO) /* 4 MiB */
#define MIN_SETORES      40

/* ---------- Helpers little-endian ---------- */
static void put16(uint8_t *p, uint16_t v) {
    p[0] = v;
    p[1] = v >> 8;
}

static void put32(uint8_t *p, uint32_t v) {
    p[0] = v;
    p[1] = v >> 8;
    p[2] = v >> 16;
    p[3] = v >> 24;
}

static uint16_t get16(const uint8_t *p) {
    return p[0] | (p[1] << 8);
}

static uint32_t get32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

/* ---------- Estado da partição ---------- */
typedef struct {
    int fd;
    uint32_t total_setores;
    uint32_t total_blocos;
    uint32_t inicio_bitmap;
    uint32_t blocos_bitmap;
    uint32_t inicio_diretorio;
    uint32_t blocos_diretorio;
    uint32_t inicio_dados;
    uint32_t blocos_livres;
    uint8_t *bitmap;   /* blocos_bitmap * TAM_BLOCO bytes */
    uint8_t *dir;      /* blocos_diretorio * TAM_BLOCO bytes */
} Part;

/* ---------- E/S por bloco ---------- */
static int ler_bloco(int fd, uint32_t b, void *buf) {
    off_t off = (off_t)b * SET_POR_BLOCO * TAM_SETOR;
    if (pread(fd, buf, TAM_BLOCO, off) == TAM_BLOCO) {
        return 0;
    }
    return -1;
}

static int gravar_bloco(int fd, uint32_t b, const void *buf) {
    off_t off = (off_t)b * SET_POR_BLOCO * TAM_SETOR;
    if (pwrite(fd, buf, TAM_BLOCO, off) == TAM_BLOCO) {
        return 0;
    }
    return -1;
}

static int ler_blocos(int fd, uint32_t ini, uint32_t n, uint8_t *buf) {
    for (uint32_t i = 0; i < n; i++) {
        if (ler_bloco(fd, ini + i, buf + (size_t)i * TAM_BLOCO)) {
            return -1;
        }
    }
    return 0;
}

static int gravar_blocos(int fd, uint32_t ini, uint32_t n, const uint8_t *buf) {
    for (uint32_t i = 0; i < n; i++) {
        if (gravar_bloco(fd, ini + i, buf + (size_t)i * TAM_BLOCO)) {
            return -1;
        }
    }
    return 0;
}

/* ---------- Bitmap ---------- */
static int bit_get(const uint8_t *bm, uint32_t b) {
    uint32_t byte = b / 8;
    uint32_t pos = b % 8;
    uint8_t mascara = 1 << pos;

    if (bm[byte] & mascara) {
        return 1;
    }
    return 0;
}

static void bit_set(uint8_t *bm, uint32_t b) {
    uint32_t byte = b / 8;
    uint32_t pos = b % 8;
    uint8_t mascara = 1 << pos;

    bm[byte] = bm[byte] | mascara;
}

static void bit_clr(uint8_t *bm, uint32_t b) {
    uint32_t byte = b / 8;
    uint32_t pos = b % 8;
    uint8_t mascara = 1 << pos;

    bm[byte] = bm[byte] & ~mascara;
}

/* first-fit a partir de inicio_dados; devolve 0 se não houver bloco livre */
static uint32_t alocar_bloco(Part *p) {
    for (uint32_t b = p->inicio_dados; b < p->total_blocos; b++) {
        if (!bit_get(p->bitmap, b)) {
            bit_set(p->bitmap, b);
            return b;
        }
    }
    return 0;
}

static uint32_t contar_livres(const Part *p) {
    uint32_t n = 0;
    for (uint32_t b = p->inicio_dados; b < p->total_blocos; b++) {
        if (!bit_get(p->bitmap, b)) {
            n++;
        }
    }
    return n;
}

/* ---------- Geometria ---------- */
static void calcular_geometria(Part *p, uint32_t total_setores) {
    p->total_setores = total_setores;
    p->total_blocos = total_setores / SET_POR_BLOCO;
    p->inicio_bitmap = 1;
    p->blocos_bitmap = (p->total_blocos + TAM_BLOCO * 8 - 1) / (TAM_BLOCO * 8);
    p->blocos_diretorio = (p->total_blocos + 127) / 128;
    if (p->blocos_diretorio < 1) {
        p->blocos_diretorio = 1;
    }
    p->inicio_diretorio = 1 + p->blocos_bitmap;
    p->inicio_dados = p->inicio_diretorio + p->blocos_diretorio;
}

/* ---------- Boot record ---------- */
static void montar_boot(const Part *p, uint8_t *s /* 512 bytes */) {
    memset(s, 0xFF, TAM_SETOR);
    memcpy(s, "JEDK", 4);
    put16(s + 8, TAM_SETOR);
    put16(s + 10, SET_POR_BLOCO);
    put32(s + 12, p->total_setores);
    put32(s + 16, p->total_blocos);
    put16(s + 20, SETORES_RESERV);
    put16(s + 22, TAM_ENTRADA);
    put32(s + 24, p->inicio_bitmap);
    put32(s + 28, p->blocos_bitmap);
    put32(s + 32, p->inicio_diretorio);
    put32(s + 36, p->blocos_diretorio);
    put32(s + 40, p->inicio_dados);
    put32(s + 44, p->blocos_livres);
}

static int gravar_boot(Part *p) {
    uint8_t b[TAM_BLOCO];
    if (ler_bloco(p->fd, 0, b)) {
        return -1;
    }
    montar_boot(p, b);   /* setor 0 */
    return gravar_bloco(p->fd, 0, b);
}

/* ---------- Abrir / validar / fechar ---------- */
static void liberar(Part *p) {
    free(p->bitmap);
    free(p->dir);
    if (p->fd >= 0) {
        close(p->fd);
    }
    p->bitmap = NULL;
    p->dir = NULL;
    p->fd = -1;
}

static int abrir_particao(Part *p, const char *disco, int rw) {
    int flags;
    memset(p, 0, sizeof *p);
    if (rw) {
        flags = O_RDWR;
    } else {
        flags = O_RDONLY;
    }
    p->fd = open(disco, flags);
    if (p->fd < 0) {
        fprintf(stderr, "erro ao abrir %s: %s\n", disco, strerror(errno));
        return -1;
    }

    uint8_t s[TAM_SETOR];
    if (pread(p->fd, s, TAM_SETOR, 0) != TAM_SETOR) {
        goto invalida;
    }
    if (memcmp(s, "JEDK", 4) != 0) {
        goto invalida;
    }
    if (get16(s + 8) != TAM_SETOR || get16(s + 10) != SET_POR_BLOCO) {
        goto invalida;
    }

    p->total_setores     = get32(s + 12);
    p->total_blocos      = get32(s + 16);
    p->inicio_bitmap     = get32(s + 24);
    p->blocos_bitmap     = get32(s + 28);
    p->inicio_diretorio  = get32(s + 32);
    p->blocos_diretorio  = get32(s + 36);
    p->inicio_dados      = get32(s + 40);
    p->blocos_livres     = get32(s + 44);

    if (p->inicio_bitmap != 1) {
        goto invalida;
    }
    if (p->inicio_diretorio != 1 + p->blocos_bitmap) {
        goto invalida;
    }
    if (p->inicio_dados != p->inicio_diretorio + p->blocos_diretorio) {
        goto invalida;
    }
    if (p->inicio_dados > p->total_blocos) {
        goto invalida;
    }
    if (p->blocos_bitmap == 0 || p->blocos_diretorio == 0) {
        goto invalida;
    }

    /* o bitmap inteiro e o diretório são lidos para a memória */
    p->bitmap = malloc((size_t)p->blocos_bitmap * TAM_BLOCO);
    p->dir    = malloc((size_t)p->blocos_diretorio * TAM_BLOCO);
    if (!p->bitmap || !p->dir) {
        fprintf(stderr, "sem memória\n");
        liberar(p);
        return -1;
    }
    if (ler_blocos(p->fd, p->inicio_bitmap, p->blocos_bitmap, p->bitmap) ||
        ler_blocos(p->fd, p->inicio_diretorio, p->blocos_diretorio, p->dir)) {
        fprintf(stderr, "erro de leitura do disco\n");
        liberar(p);
        return -1;
    }
    return 0;

invalida:
    fprintf(stderr, "partição não formatada ou inválida\n");
    liberar(p);
    return -1;
}

/* ---------- Diretório ---------- */
static uint8_t *entrada(Part *p, uint32_t i) {
    return p->dir + (size_t)i * TAM_ENTRADA;
}

static uint32_t total_entradas(const Part *p) {
    return p->blocos_diretorio * ENTR_POR_BLOCO;
}

static int nome_valido(const char *n) {
    size_t len = strlen(n);
    if (len == 0 || len > MAX_NOME) {
        return 0;
    }
    for (size_t i = 0; i < len; i++) {
        char c = n[i];
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (c >= '0' && c <= '9') || c == '.' || c == '-' || c == '_')) {
            return 0;
        }
    }
    return 1;
}

/* devolve índice da entrada ocupada com esse nome, ou -1 */
static int64_t buscar(Part *p, const char *nome) {
    for (uint32_t i = 0; i < total_entradas(p); i++) {
        uint8_t *e = entrada(p, i);
        if (e[0] == 0x01 && strncmp((char *)e + 14, nome, 50) == 0) {
            return i;
        }
    }
    return -1;
}

static int64_t primeira_livre(Part *p) {
    for (uint32_t i = 0; i < total_entradas(p); i++) {
        if (entrada(p, i)[0] == 0x00) {
            return i;
        }
    }
    return -1;
}

/* grava bitmap, diretório e contador de blocos livres (fim de operação bem-sucedida) */
static int finalizar(Part *p) {
    p->blocos_livres = contar_livres(p);
    if (gravar_blocos(p->fd, p->inicio_bitmap, p->blocos_bitmap, p->bitmap) ||
        gravar_blocos(p->fd, p->inicio_diretorio, p->blocos_diretorio, p->dir) ||
        gravar_boot(p)) {
        fprintf(stderr, "erro de escrita no disco\n");
        return -1;
    }
    fsync(p->fd);
    return 0;
}

/* ---------- format ---------- */
static int cmd_format(const char *disco, const char *arg) {
    char *fim;
    unsigned long long ts = strtoull(arg, &fim, 10);
    if (*arg == '\0' || *fim != '\0' || ts > 0xFFFFFFFFull) {
        fprintf(stderr, "quantidade de setores inválida\n");
        return 1;
    }
    Part p;
    memset(&p, 0, sizeof p);
    calcular_geometria(&p, (uint32_t)ts);
    if (ts < MIN_SETORES || p.total_blocos < p.inicio_dados + 2) {
        fprintf(stderr, "partição muito pequena (mínimo %d setores)\n", MIN_SETORES);
        return 1;
    }

    p.fd = open(disco, O_RDWR | O_CREAT, 0644);
    if (p.fd < 0) {
        fprintf(stderr, "erro ao abrir %s: %s\n", disco, strerror(errno));
        return 1;
    }
    struct stat st;
    if (fstat(p.fd, &st) == 0 && S_ISREG(st.st_mode) &&
        st.st_size < (off_t)ts * TAM_SETOR) {
        if (ftruncate(p.fd, (off_t)ts * TAM_SETOR)) {
            fprintf(stderr, "erro ao dimensionar imagem: %s\n", strerror(errno));
            close(p.fd);
            return 1;
        }
    }

    /* bitmap: metadados ocupados, dados livres, bits além do fim = 1 */
    size_t bm_bytes = (size_t)p.blocos_bitmap * TAM_BLOCO;
    p.bitmap = malloc(bm_bytes);
    p.dir = calloc(p.blocos_diretorio, TAM_BLOCO);
    if (!p.bitmap || !p.dir) {
        fprintf(stderr, "sem memória\n");
        liberar(&p);
        return 1;
    }
    memset(p.bitmap, 0, bm_bytes);
    for (uint32_t b = 0; b < p.inicio_dados; b++) {
        bit_set(p.bitmap, b);
    }
    for (uint32_t b = p.total_blocos; b < (uint32_t)(bm_bytes * 8); b++) {
        bit_set(p.bitmap, b);
    }

    /* bloco 0: boot record no setor 0, setores 1..7 = 0xFF */
    uint8_t b0[TAM_BLOCO];
    memset(b0, 0xFF, sizeof b0);
    p.blocos_livres = contar_livres(&p);
    montar_boot(&p, b0);

    if (gravar_bloco(p.fd, 0, b0) || finalizar(&p)) {
        liberar(&p);
        return 1;
    }

    printf("formatado: %u setores, %u blocos, bitmap=%u bloco(s), diretório=%u bloco(s) "
           "(%u entradas), dados a partir do bloco %u, %u blocos livres\n",
           p.total_setores, p.total_blocos, p.blocos_bitmap, p.blocos_diretorio,
           total_entradas(&p), p.inicio_dados, p.blocos_livres);
    liberar(&p);
    return 0;
}

/* ---------- put (host -> JeDisk) ---------- */
static int cmd_put(const char *disco, const char *origem, const char *nome) {
    if (!nome_valido(nome)) {
        fprintf(stderr, "nome inválido (use letras, dígitos, '.', '-', '_' e até %d caracteres)\n", MAX_NOME);
        return 1;
    }
    FILE *f = fopen(origem, "rb");
    if (!f) {
        fprintf(stderr, "erro ao abrir %s: %s\n", origem, strerror(errno));
        return 1;
    }
    fseeko(f, 0, SEEK_END);
    off_t tam = ftello(f);
    fseeko(f, 0, SEEK_SET);
    if (tam < 0 || (uint64_t)tam > MAX_TAMANHO) {
        fprintf(stderr, "arquivo maior que o máximo de 4 MiB\n");
        fclose(f);
        return 1;
    }
    size_t tam_alloc;
    if (tam) {
        tam_alloc = (size_t)tam;
    } else {
        tam_alloc = 1;
    }
    uint8_t *dados = malloc(tam_alloc);
    if (!dados || fread(dados, 1, (size_t)tam, f) != (size_t)tam) {
        fprintf(stderr, "erro ao ler %s\n", origem);
        free(dados);
        fclose(f);
        return 1;
    }
    fclose(f);

    Part p;
    if (abrir_particao(&p, disco, 1)) {
        free(dados);
        return 1;
    }
    int rc = 1;
    uint32_t nd = ((uint32_t)tam + TAM_BLOCO - 1) / TAM_BLOCO;
    uint32_t blocos[MAX_BLOCOS_DADOS + 1];   /* [0] = índice */

    if (buscar(&p, nome) >= 0) {
        fprintf(stderr, "já existe arquivo com esse nome\n");
        goto fim;
    }
    int64_t ie = primeira_livre(&p);
    if (ie < 0) {
        fprintf(stderr, "diretório cheio\n");
        goto fim;
    }

    /* aloca índice + dados em memória; só persiste se tudo der certo */
    for (uint32_t i = 0; i < nd + 1; i++) {
        blocos[i] = alocar_bloco(&p);
        if (blocos[i] == 0) {
            fprintf(stderr, "espaço insuficiente\n");
            goto fim;
        }
    }

    /* blocos de dados (último completado com zeros) */
    uint8_t buf[TAM_BLOCO];
    for (uint32_t k = 0; k < nd; k++) {
        memset(buf, 0, sizeof buf);
        size_t off = (size_t)k * TAM_BLOCO;
        size_t n = (size_t)tam - off;
        if (n > TAM_BLOCO) {
            n = TAM_BLOCO;
        }
        memcpy(buf, dados + off, n);
        if (gravar_bloco(p.fd, blocos[k + 1], buf)) {
            fprintf(stderr, "erro de escrita\n");
            goto fim;
        }
    }
    /* bloco de índice: posições não usadas = 0 */
    memset(buf, 0, sizeof buf);
    for (uint32_t k = 0; k < nd; k++) {
        put32(buf + 4 * k, blocos[k + 1]);
    }
    if (gravar_bloco(p.fd, blocos[0], buf)) {
        fprintf(stderr, "erro de escrita\n");
        goto fim;
    }

    /* entrada de diretório */
    uint8_t *e = entrada(&p, (uint32_t)ie);
    memset(e, 0, TAM_ENTRADA);
    e[0] = 0x01;
    e[1] = 0xFF;
    put32(e + 2, (uint32_t)tam);
    put32(e + 6, blocos[0]);
    put32(e + 10, (uint32_t)time(NULL));
    strncpy((char *)e + 14, nome, 49);

    if (finalizar(&p)) {
        goto fim;
    }
    printf("copiado: %s (%lld bytes, %u bloco(s) de dados + 1 de índice, índice no bloco %u)\n",
           nome, (long long)tam, nd, blocos[0]);
    rc = 0;
fim:
    free(dados);
    liberar(&p);
    return rc;
}

/* ---------- get (JeDisk -> host) ---------- */
static int cmd_get(const char *disco, const char *nome, const char *destino) {
    Part p;
    if (abrir_particao(&p, disco, 0)) {
        return 1;
    }
    int rc = 1;
    int64_t i = buscar(&p, nome);
    if (i < 0) {
        fprintf(stderr, "arquivo não encontrado\n");
        liberar(&p);
        return 1;
    }
    uint8_t *e = entrada(&p, (uint32_t)i);
    uint32_t tam = get32(e + 2);
    uint32_t bi = get32(e + 6);
    if (bi < p.inicio_dados || bi >= p.total_blocos) {
        fprintf(stderr, "bloco de índice inválido\n");
        liberar(&p);
        return 1;
    }
    FILE *out = fopen(destino, "wb");
    if (!out) {
        fprintf(stderr, "erro ao criar %s: %s\n", destino, strerror(errno));
        liberar(&p);
        return 1;
    }

    uint8_t idx[TAM_BLOCO];
    uint8_t buf[TAM_BLOCO];
    if (ler_bloco(p.fd, bi, idx)) {
        fprintf(stderr, "erro de leitura\n");
        goto fim;
    }
    uint32_t nd = (tam + TAM_BLOCO - 1) / TAM_BLOCO;
    if (nd > PTRS_POR_INDICE) {
        fprintf(stderr, "metadados corrompidos\n");
        goto fim;
    }
    for (uint32_t k = 0; k < nd; k++) {
        uint32_t b = get32(idx + 4 * k);
        if (b < p.inicio_dados || b >= p.total_blocos || ler_bloco(p.fd, b, buf)) {
            fprintf(stderr, "bloco de dados inválido\n");
            goto fim;
        }
        size_t n = tam - (size_t)k * TAM_BLOCO;
        if (n > TAM_BLOCO) {
            n = TAM_BLOCO;
        }
        if (fwrite(buf, 1, n, out) != n) {
            fprintf(stderr, "erro de escrita em %s\n", destino);
            goto fim;
        }
    }
    printf("copiado: %s -> %s (%u bytes)\n", nome, destino, tam);
    rc = 0;
fim:
    fclose(out);
    liberar(&p);
    return rc;
}

/* ---------- ls ---------- */
static int cmd_ls(const char *disco) {
    Part p;
    if (abrir_particao(&p, disco, 0)) {
        return 1;
    }
    uint32_t n = 0;
    printf("%-50s %10s  %-19s %s\n", "NOME", "TAMANHO", "CRIAÇÃO (UTC)", "ÍNDICE");
    for (uint32_t i = 0; i < total_entradas(&p); i++) {
        uint8_t *e = entrada(&p, i);
        if (e[0] != 0x01) {
            continue;
        }
        time_t t = get32(e + 10);
        char data[32];
        struct tm *tm = gmtime(&t);
        strftime(data, sizeof data, "%Y-%m-%d %H:%M:%S", tm);
        printf("%-50s %10u  %-19s %u\n", (char *)e + 14, get32(e + 2), data, get32(e + 6));
        n++;
    }
    printf("%u arquivo(s); %u de %u blocos livres (%u KiB livres)\n",
           n, p.blocos_livres, p.total_blocos - p.inicio_dados,
           p.blocos_livres * (TAM_BLOCO / 1024));
    liberar(&p);
    return 0;
}

/* ---------- rm ---------- */
static int cmd_rm(const char *disco, const char *nome) {
    Part p;
    if (abrir_particao(&p, disco, 1)) {
        return 1;
    }
    int64_t i = buscar(&p, nome);
    if (i < 0) {
        fprintf(stderr, "arquivo não encontrado\n");
        liberar(&p);
        return 1;
    }
    uint8_t *e = entrada(&p, (uint32_t)i);
    uint32_t tam = get32(e + 2);
    uint32_t bi = get32(e + 6);
    if (bi < p.inicio_dados || bi >= p.total_blocos) {
        fprintf(stderr, "bloco de índice inválido\n");
        liberar(&p);
        return 1;
    }
    uint8_t idx[TAM_BLOCO];
    if (ler_bloco(p.fd, bi, idx)) {
        fprintf(stderr, "erro de leitura\n");
        liberar(&p);
        return 1;
    }
    uint32_t nd = (tam + TAM_BLOCO - 1) / TAM_BLOCO;
    if (nd > PTRS_POR_INDICE) {
        fprintf(stderr, "metadados corrompidos\n");
        liberar(&p);
        return 1;
    }
    for (uint32_t k = 0; k < nd; k++) {
        uint32_t b = get32(idx + 4 * k);
        if (b >= p.inicio_dados && b < p.total_blocos) {
            bit_clr(p.bitmap, b);
        }
    }
    bit_clr(p.bitmap, bi);
    memset(e, 0, TAM_ENTRADA);        /* entrada inteira zerada */
    int rc = 0;
    if (finalizar(&p)) {
        rc = 1;
    }
    if (!rc) {
        printf("removido: %s\n", nome);
    }
    liberar(&p);
    return rc;
}

/* ---------- main ---------- */
static void uso(const char *a0) {
    fprintf(stderr,
        "uso:\n"
        "  %s <disco> format <total_setores>\n"
        "  %s <disco> put <arquivo> [nome]\n"
        "  %s <disco> get <nome> <destino>\n"
        "  %s <disco> ls\n"
        "  %s <disco> rm <nome>\n", a0, a0, a0, a0, a0);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        uso(argv[0]);
        return 1;
    }
    const char *disco = argv[1];
    const char *cmd = argv[2];

    if (!strcmp(cmd, "format") && argc == 4) {
        return cmd_format(disco, argv[3]);
    }
    if (!strcmp(cmd, "put") && (argc == 4 || argc == 5)) {
        const char *nome;
        if (argc == 5) {
            nome = argv[4];
        } else {
            nome = strrchr(argv[3], '/');
        }
        if (argc == 4) {
            if (nome) {
                nome = nome + 1;
            } else {
                nome = argv[3];
            }
        }
        return cmd_put(disco, argv[3], nome);
    }
    if (!strcmp(cmd, "get") && argc == 5) {
        return cmd_get(disco, argv[3], argv[4]);
    }
    if (!strcmp(cmd, "ls") && argc == 3) {
        return cmd_ls(disco);
    }
    if (!strcmp(cmd, "rm") && argc == 4) {
        return cmd_rm(disco, argv[3]);
    }
    uso(argv[0]);
    return 1;
}
