/* Answers driver.wf's requests, in the file named, with C's long double, for a comparison on
 * x86-64 Linux, where that type is the x87 80-bit format. The operands are
 * volatile, so every operation runs on the processor. */
#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(LDBL_MANT_DIG == 64 && LDBL_MAX_EXP == 16384, "long double is not x87's");

static char text[21381];

static void print_value(long double value) {
    uint64_t significand;
    uint16_t word;
    if (isnan(value)) {
        printf("nan");
        return;
    }
    memcpy(&significand, &value, sizeof significand);
    memcpy(&word, (char *)&value + sizeof significand, sizeof word);
    printf("%04x %016llx", word, (unsigned long long)significand);
}

/* strtold over the whole window: the kind of reply, with the value in place. */
static const char *read_value(const char *start, size_t length, long double *value) {
    char *end;
    errno = 0;
    *value = strtold(start, &end);
    if (length == 0 || isspace((unsigned char)start[0]) || (size_t)(end - start) != length ||
        memchr(start, '(', length) != NULL)
        return "syntax";
    if (errno == ERANGE && isinf(*value)) return "overflow";
    if (errno == ERANGE && *value == 0) return "underflow";
    return "ok";
}

/* The conditions of Redis's string2ld. */
static int accepted(const char *start, size_t length, long double *value) {
    return strcmp(read_value(start, length, value), "ok") == 0 && !isnan(*value);
}

static void print_integer(volatile long double value) {
    long long integer;
    if (!(value >= -0x1p63L && value < 0x1p63L)) {
        printf("none");
        return;
    }
    __asm__ __volatile__("fldt %1\n\tfisttpll %0" : "=m"(integer) : "m"(value) : "st");
    printf("%016llx", (unsigned long long)integer);
}

static void print_fixed(long double value, int places) {
    if (isnan(value)) {
        printf("nan");
        return;
    }
    snprintf(text, sizeof text, "%.*Lf", places, value);
    printf("%s", text);
}

static void answer(char *line, size_t length) {
    volatile long double left, right;
    long double value;
    char *rest = line + 1;
    char *space = strchr(rest, ' ');
    const char *kind;
    switch (line[0]) {
    case 'R':
        kind = read_value(rest, length - 1, &value);
        printf("%s", kind);
        if (strcmp(kind, "syntax") != 0) {
            printf(" ");
            print_value(value);
        }
        return;
    case 'T':
        if (!accepted(rest, length - 1, &value)) {
            printf("refused");
            return;
        }
        left = value;
        right = 1000.0L;
        left = left * right;
        print_integer(ceill(left));
        return;
    case 'C':
        left = strtold(rest, NULL);
        print_value(ceill(left));
        return;
    case 'I':
        print_integer(strtold(rest, NULL));
        return;
    case 'N':
        left = (long double)(int64_t)strtoull(rest, NULL, 16);
        print_value(left);
        return;
    case 'F':
        print_fixed(strtold(space, NULL), atoi(rest));
        return;
    case 'J': {
        *space = '\0';
        if (!accepted(rest, (size_t)(space - rest), &value)) {
            printf("refused");
            return;
        }
        left = value;
        if (!accepted(space + 1, length - (size_t)(space + 1 - line), &value)) {
            printf("refused");
            return;
        }
        right = value;
        print_fixed(left + right, 17);
        return;
    }
    case 'B': {
        /* The same magnitude as hexadecimal text, which strtold rounds once. */
        char number[80];
        snprintf(number, sizeof number, "%c0x%.33sp%lld", rest[0], rest + 1,
                 atoll(space) - 16446 - 68);
        print_value(strtold(number, NULL));
        return;
    }
    case 'Z':
        print_value(rest[0] == '-' ? -0.0L : 0.0L);
        return;
    case 'Y':
        print_value(rest[0] == '-' ? -HUGE_VALL : HUGE_VALL);
        return;
    default:
        left = strtold(rest, NULL);
        right = strtold(space, NULL);
        print_value(line[0] == '+'   ? left + right
                    : line[0] == '-' ? left - right
                    : line[0] == '*' ? left * right
                                     : left / right);
    }
}

int main(int count, char **arguments) {
    char *line = NULL;
    size_t capacity = 0;
    ssize_t length;
    FILE *requests = count == 2 ? fopen(arguments[1], "r") : NULL;
    if (requests == NULL) return 2;
    while ((length = getline(&line, &capacity, requests)) > 0) {
        line[--length] = '\0';
        answer(line, (size_t)length);
        printf("\n");
    }
    return ferror(requests) || fflush(stdout) != 0;
}
