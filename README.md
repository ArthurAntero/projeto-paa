# Formalização do Selection Sort em Rocq

Projeto final da disciplina **Projeto e Análise de Algoritmos (PAA 2026/1)** — Universidade de Brasília.

Formalização e prova de correção do algoritmo Selection Sort utilizando o assistente de provas **Rocq 9.0.1**.

## Participantes

| Nome                                       | Matrícula  |
| ------------------------------------------ | ---------- |
| Breno Temoteo de Queiroz Guimarães Elias   | 261012228  |
| Arthur de Sá Antero                        | 212006577  |
| Thiago Veras Rodrigues Queiroz             | 211055370  |

## Vídeo de apresentação

📺 [Assista aqui](https://youtu.be/1lN1aJ8chd0)

---

## Sobre o Projeto

O objetivo é provar formalmente que o algoritmo Selection Sort é correto, ou seja, que dado uma lista de naturais `l`, a função `ss l` retorna uma lista **ordenada** que é uma **permutação** de `l`.

### Correção identificada

O código base fornecido pelo professor continha um bug na função `ss`: a recursão era feita sobre `tl` (lista sem o primeiro elemento `h`) em vez de `remove_one m l` (lista sem o mínimo `m`). Isso causava duplicação de elementos e perda de outros. Exemplo:

```
ss [3;1;2] = [1;1;2]  (* errado: perdeu o 3, duplicou o 1 *)
```

A correção introduz a função auxiliar `remove_one` e redefine `ss` para recursionar sobre `remove_one m l`.

---

## Estrutura do Projeto

```
selection_sort/
├── src/
│   └── selection_sort.v   # Arquivo principal com definições e provas
├── latex/                 # Relatório em LaTeX
└── README.md
```

### Principais definições e lemas

| Nome                    | Tipo     | Descrição                                                  |
| ----------------------- | -------- | ---------------------------------------------------------- |
| `select_min`            | Function | Retorna o menor elemento da lista                          |
| `remove_one`            | Fixpoint | Remove a primeira ocorrência de x na lista                 |
| `ss`                    | Function | Selection Sort corrigido                                   |
| `select_min_correct`    | Lemma    | O resultado de `select_min` é mínimo de todos os elementos |
| `select_min_in`         | Lemma    | O resultado de `select_min` pertence à lista               |
| `select_min_nonempty`   | Lemma    | Lista não vazia possui mínimo retornado por `select_min`   |
| `remove_one_length`     | Lemma    | Remover um elemento diminui o tamanho da lista             |
| `remove_one_perm`       | Lemma    | Remoção de uma ocorrência preserva a permutação            |
| `remove_one_sublist`    | Lemma    | Elementos de `remove_one x l` pertencem a `l`              |
| `le_all_remove_one`     | Lemma    | Minimalidade preservada após remoção                       |
| `le_all_ss`             | Lemma    | Minimalidade preservada após `ss`                          |
| `ss_sorted`             | Lemma    | `ss l` está sempre ordenado                                |
| `ss_permuta`            | Lemma    | `ss l` é uma permutação de `l`                             |
| `selectionsort_correct` | Theorem  | `ss l` é ordenado e é permutação de `l`                    |

---

## Instalação

### Pré-requisitos

- Ubuntu 22.04 ou superior (ou WSL2 no Windows)
- curl

### 1. Instalar o opam

```bash
sudo apt install opam
```

### 2. Inicializar o opam

```bash
opam init
# Responda 'y' para ambas as perguntas
eval $(opam env)
```

### 3. Instalar o Rocq (Coq)

```bash
opam install coq
eval $(opam env)
```

Verifique a instalação:

```bash
coqc --version
# The Rocq Prover, version 9.0.1
```

---

## Configuração do VS Code

### 1. Instalar o VS Code

Baixe em [https://code.visualstudio.com](https://code.visualstudio.com).

### 2. Instalar a extensão VsRocq

Abra o VS Code, vá em Extensions (`Ctrl+Shift+X`), pesquise por **VsRocq** e instale.

### 3. Instalar o servidor de linguagem

```bash
opam install vsrocq-language-server
eval $(opam env)
```

Reinicie o VS Code após a instalação.

### 4. Uso interativo

Abra o arquivo `.v` no VS Code. O painel **Rocq Goals** aparecerá à direita mostrando o estado das provas em tempo real.

| Ação              | Atalho    |
| ----------------- | --------- |
| Avançar 1 comando | `Alt + ↓` |
| Voltar 1 comando  | `Alt + ↑` |
| Ir até o cursor   | `Alt + →` |

Se o painel não aparecer: `Ctrl+Shift+P` → "Rocq: Show Goals".

---

## Como compilar

```bash
cd src/
coqc selection_sort.v
```

Se não houver erros, todas as provas foram verificadas com sucesso.

---

## Versões utilizadas

| Software               | Versão                      |
| ---------------------- | --------------------------- |
| Rocq (Coq)             | 9.0.1                       |
| OCaml                  | 4.13.1                      |
| opam                   | 2.1.2                       |
| vsrocq-language-server | compatível com Rocq >= 8.18 |
