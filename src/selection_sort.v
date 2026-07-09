(* begin hide *)
Require Import Arith List Lia.
Require Import Recdef.
Require Import Sorted.
Require Import Permutation.
Require Import Recdef.
(* end hide *)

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

Fixpoint remove_one (x: nat) (l: list nat) : list nat :=
  match l with
  | nil => nil
  | h::tl => if h =? x then tl else h :: remove_one x tl
  end.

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

Lemma select_min_nonempty : forall l,
  l <> nil -> exists m, select_min l = Some m.
Proof.
  intros l Hnn.
  functional induction (select_min l).
  - contradiction.
  - exists h. reflexivity.
  - apply IHo. discriminate.
  - apply IHo. discriminate.
Qed.

Lemma remove_one_perm : forall x l,
  In x l -> Permutation l (x :: remove_one x l).
Proof.
  intros x l H.
  induction l as [| h tl IH].
  - contradiction.
  - simpl in *.
    destruct (h =? x) eqn:E.
    + apply Nat.eqb_eq in E.
      subst.
      apply Permutation_refl.
    + destruct H as [H | H].
      * subst.
        apply Nat.eqb_neq in E.
        contradiction.
      * specialize (IH H).
        transitivity (h :: x :: remove_one x tl).
        -- apply perm_skip.
           exact IH.
        -- apply perm_swap.
Qed.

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

Lemma remove_one_sublist: forall x y l, In y (remove_one x l) -> In y l.
Proof.
  intros x y l H. induction l as [|h tl IH].
  - inversion H.
  - simpl in H. destruct (h =? x) eqn:E.
    + right. exact H.
    + destruct H as [H1 | H2].
      * left. exact H1.
      * right. apply IH. exact H2.
Qed.

Lemma le_all_remove_one: forall x l m, le_all m l -> le_all m (remove_one x l).
Proof.
  intros x l m H. unfold le_all. intros y Hy.
  apply H. apply remove_one_sublist with x. exact Hy.
Qed.

Lemma le_all_ss: forall l m, le_all m l -> le_all m (ss l).
Proof.
  intro l. functional induction (ss l).
  - intros m H. unfold le_all. intros y Hy. inversion Hy.
  - intros m H. unfold le_all. intros y Hy. inversion Hy.
  - intros x Hx. unfold le_all. intros y Hy.
    destruct Hy as [Hy | Hy].
    + subst. apply Hx. apply select_min_in. exact e0.
    + apply IHl0.
      * apply le_all_remove_one. exact Hx.
      * exact Hy.
Qed.

Lemma ss_sorted: forall l, Sorted le (ss l).
Proof.
  intro l. functional induction (ss l).
  - constructor.
  - constructor.
  - apply Sorted_cons.
    + exact IHl0.
    + assert (Hle: le_all m (ss (remove_one m (h :: tl)))).
      { apply le_all_ss. apply le_all_remove_one.
        apply select_min_correct. exact e0. }
      destruct (ss (remove_one m (h :: tl))) eqn:E.
      * constructor.
      * constructor. apply Hle. left. reflexivity.
Qed.

Lemma ss_permuta : forall l, Permutation l (ss l).
Proof.
  intro l.
  functional induction (ss l).
  - constructor.
  - exfalso.
    assert (Hne : h :: tl <> nil) by discriminate.
    destruct (select_min_nonempty (h :: tl) Hne) as [m Hm].
    match goal with
    | H : select_min (h :: tl) = None |- _ =>
        rewrite H in Hm; discriminate
    end.
  - transitivity (m :: remove_one m (h :: tl)).
    + apply remove_one_perm.
      apply select_min_in.
      match goal with
      | H : select_min (h :: tl) = Some m |- _ => exact H
      end.
    + apply perm_skip.
      match goal with
      | IH : Permutation (remove_one m (h :: tl)) (ss (remove_one m (h :: tl))) |- _ =>
          exact IH
      end.
Qed.

Theorem selectionsort_correct: forall l, Sorted le (ss l) /\ Permutation l (ss l).
Proof.
  intro l.
  split.
  - apply ss_sorted.
  - apply ss_permuta.
Qed.
 
(** Repositório: %\url{https://github.com/flaviodemoura/selection_sort}% *)
