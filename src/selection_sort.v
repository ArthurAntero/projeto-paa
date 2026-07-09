(* begin hide *)
Require Import Arith List Lia.
Require Import Recdef.
Require Import Sorted.
Require Import Permutation.
Require Import Recdef.
(* end hide *)

(** A função [select_min] a seguir, recebe uma lista de naturais e retorna o menor elemento desta lista. Se a lista for vazia, [select_min nil] retorna None. *)

Function select_min (l : list nat) {measure length l} : option nat :=
  match l with
  | nil => None
  | h::nil => Some h
  | h1::h2::tl => if h1 <=? h2 then select_min (h1::tl) else select_min (h2::tl)
  end.
Proof.
  - auto.
  - auto.
Defined.

Definition le_all x l := forall y, In y l -> x <= y.

(** A correção da função [select_min] é estabelecida provando-se que, se [select_min l] retorna um natural [m] então [m] é menor ou igual do que todos os elementos de [l]. *)

Lemma select_min_correct : forall l m, select_min l = Some m -> le_all m l.
Proof.
  intros l m H. functional induction (select_min l).
  - discriminate.
  - injection H as H. subst.
    unfold le_all. intros y Hy.
    destruct Hy as [Hy | Hy].
    + subst. lia.
    + contradiction.
  - unfold le_all. intros y Hy.
    apply IHo in H. unfold le_all in H.
    apply Nat.leb_le in e0.
    destruct Hy as [Hy | [Hy | Hy]].
    + subst. apply H. left. reflexivity.
    + subst.
      assert (Hm := H h1 (or_introl eq_refl)).
      lia.
    + apply H. right. exact Hy.
- unfold le_all. intros y Hy.
    apply IHo in H. unfold le_all in H.
    apply Nat.leb_nle in e0. apply not_le in e0.
    destruct Hy as [Hy | [Hy | Hy]].
    + subst.
      assert (Hm := H h2 (or_introl eq_refl)).
      lia.
    + subst. apply H. left. reflexivity.
    + apply H. right. exact Hy.
Qed.

(** Função auxiliar que remove a primeira ocorrência de x na lista l. *)

Fixpoint remove_one (x: nat) (l: list nat) : list nat :=
  match l with
  | nil => nil
  | h::tl => if h =? x then tl else h :: remove_one x tl
  end.

(** Lema auxiliar: remover um elemento presente diminui o tamanho da lista. *)

Lemma remove_one_length: forall l x, In x l -> length (remove_one x l) < length l.
Proof.
  induction l as [|h tl IH].
  - intros x H. inversion H.
  - intros x H. simpl. destruct (h =? x) eqn:E.
    + simpl. lia.
    + simpl.
      destruct H as [H1 | H2].
      * apply Nat.eqb_neq in E. contradiction.
      * assert (IH' := IH x H2). lia.
Qed.

(** Lema auxiliar: o resultado de select_min pertence à lista original. *)

Lemma select_min_in : forall l m, select_min l = Some m -> In m l.
Proof.
  intros l m H. functional induction (select_min l).
  - discriminate.
  - injection H. intros. subst. left. reflexivity.
  - apply IHo in H. destruct H as [H1 | H2].
    + left. exact H1.
    + right. right. exact H2.
  - apply IHo in H. destruct H as [H1 | H2].
    + right. left. exact H1.
    + right. right. exact H2.
Qed.

(** A função principal [ss] recebe uma lista de naturais [l], e retorna uma permutação ordenada de [l]. Corrigida para recursionar em [remove_one m l] em vez de [tl], garantindo que o mínimo encontrado seja de fato removido. *)

Function ss (l: list nat) {measure length l} :=
  match l with
  | nil => nil
  | h::tl => match select_min l with
             | None => nil
             | Some m => m :: ss (remove_one m l)
             end
  end.
Proof.
  intros l h tl Hl m Hm.
  apply remove_one_length.
  apply select_min_in.
  exact Hm.
Defined.

(** A correção do algoritmo [ss] é obtida a partir da prova de que [ss] retorna uma permutação ordenada da lista de entrada. *)


(** Repositório: %\url{https://github.com/flaviodemoura/selection_sort}% *)