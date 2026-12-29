/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    smt2_util.cpp

Abstract:

    Goodies for SMT2 standard

Author:

    Leonardo (leonardo) 2012-10-20

Notes:

--*/
#include "util/smt2_util.h"

bool is_smt2_simple_symbol_char(char s) {
    return 
        ('0' <= s && s <= '9') ||
        ('a' <= s && s <= 'z') ||
        ('A' <= s && s <= 'Z') ||
        s == '~' || s == '!' || s == '@' || s == '$' || s == '%' || s == '^' || s == '&' ||
        s == '*' || s == '_' || s == '-' || s == '+' || s == '=' || s == '<' || s == '>' ||
        s == '.' || s == '?' || s == '/';
}

// Characters allowed between the bars of a quoted symbol (SMT-LIB 2.7, Section 3.1):
// whitespace and printable characters except '|' and '\'.
static bool is_smt2_quoted_symbol_char(char c) {
    unsigned char u = static_cast<unsigned char>(c);
    if (u == '|' || u == '\\')
        return false;
    return u == '\t' || u == '\n' || u == '\r' || (32 <= u && u <= 126) || 128 <= u;
}

static bool is_smt2_reserved_word(char const * s) {
    static char const * const reserved[] = {
        "BINARY", "DECIMAL", "HEXADECIMAL", "NUMERAL", "STRING",
        "_", "!", "as", "lambda", "let", "exists", "forall", "match", "par",
        // command names are reserved words too
        "assert", "check-sat", "check-sat-assuming", "declare-const", "declare-datatype",
        "declare-datatypes", "declare-fun", "declare-sort", "declare-sort-parameter",
        "define-const", "define-fun", "define-fun-rec", "define-funs-rec", "define-sort",
        "echo", "exit", "get-assertions", "get-assignment", "get-info", "get-model",
        "get-option", "get-proof", "get-unsat-assumptions", "get-unsat-core", "get-value",
        "pop", "push", "reset", "reset-assertions", "set-info", "set-logic", "set-option"
    };
    for (char const * r : reserved)
        if (strcmp(s, r) == 0)
            return true;
    return false;
}

// A name needs quoting unless it already is a symbol: either a simple symbol, or a
// quoted symbol |...| (#1621) whose body has no '|' or '\'.
bool is_smt2_quoted_symbol(char const * s) {
    if (s == nullptr)
        return false;
    if (s[0] == 0)
        return true;
    if ('0' <= s[0] && s[0] <= '9')
        return true;
    size_t len = strlen(s);
    if (len >= 2 && s[0] == '|' && s[len-1] == '|') {
        for (size_t i = 1; i + 1 < len; ++i)
            if (!is_smt2_quoted_symbol_char(s[i]))
                return true;
        return false;
    }
    for (size_t i = 0; i < len; ++i)
        if (!is_smt2_simple_symbol_char(s[i]))
            return true;
    return is_smt2_reserved_word(s);
}

bool is_smt2_quoted_symbol(symbol const & s) {
    if (s.is_numerical())
        return false;
    return is_smt2_quoted_symbol(s.bare_str());
}

// SMT-LIB has no escapes in quoted symbols and no symbol can contain '|' or '\',
// so such characters (and control characters) are replaced by '_'.
std::string mk_smt2_quoted_symbol(symbol const & s) {
    SASSERT(is_smt2_quoted_symbol(s));
    string_buffer<> buffer;
    buffer.append('|');
    char const * str = s.bare_str();
    while (*str) {
        buffer.append(is_smt2_quoted_symbol_char(*str) ? *str : '_');
        str++;
    }
    buffer.append('|');
    return std::string(buffer.c_str());
}
