(**

 The interpretation of higher-order logic in the completion

 Given a preorder tripos with natural numbers, we show that the logic in its completion
 can be reduced to the preorder tripos that one started with. The proof mainly recollects
 that the morphism to the complete preserve all logical formulas.

 Content
 1. Interpretation of terms in the completion
 2. Interpretation of formulas in the completion
 3. Validity in the completion

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Functors.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Construction.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Naturals.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.WeakTriposInterpretation.
Require Import HigherOrderLogic.PreorderTriposInterpretation.

Local Open Scope cat.
Local Open Scope hd.

Section CompletionInterpretation.
  Context {B : UU}
          (H : preorder_tripos_with_nats)
          (J : B → ty H).
  
  Let N : first_order_preorder_hyperdoctrine_nats H
    := nats_of_preorder_tripos_with_nats H.

  Let Hc : weak_tripos_with_nats
   := preorder_tripos_with_nats_completion H.

  Let Nc : first_order_hyperdoctrine_nats Hc
    := nats_of_weak_tripos_with_nats Hc.

  Let FF
    : disp_functor
        (functor_identity _)
        (hyperdoctrine_formula_disp_cat H)
        (hyperdoctrine_formula_disp_cat Hc)
    := hyperdoctrine_completion_disp_cat_functor
         (hyperdoctrine_formula_disp_cat H)
         (locally_propositional_preorder_hyperdoctrine H) .

  (** * 1. Interpretation of terms in the completion *)
  Proposition interpret_tm_completion
              {Γ A : Ty B}
              (t : Tm Γ A)
    : interpret_tm_preorder_tripos H J t = interpret_tm_weak_tripos Hc J t.
  Proof.
    revert t.
    use setquotunivprop'.
    {
      intro.
      apply homset_property.
    }
    intro t.
    apply idpath.
  Qed.

  (** * 2. Interpretation of formulas in the completion *)
  Definition interpret_form_completion
             {Γ : Ty B}
             (φ : Form Γ)
    : FF _ (interpret_form_preorder_tripos H J φ)
      =
      interpret_form_weak_tripos Hc J φ.
  Proof.
    induction φ as [ Γ₂ | Γ₂
                   | Γ₂ φ IHφ ψ IHψ | Γ₂ φ IHφ ψ IHψ  | Γ₂ φ IHφ ψ IHψ
                   | Γ₂ A φ IHφ | Γ₂ A φ IHφ
                   | Γ₂ A t₁ t₂
                   | Γ₂ A t₁ t₂ ].
    - etrans.
      {
        apply to_completion_truth.
      }
      apply idpath.
    - etrans.
      {
        apply to_completion_false.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_conj
                 H
                 (interpret_form_preorder_tripos H J φ)
                 (interpret_form_preorder_tripos H J ψ)).
      }
      etrans.
      {
        apply maponpaths.
        exact IHψ.
      }
      etrans.
      {
        apply maponpaths_2.
        exact IHφ.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_disj
                 H
                 (interpret_form_preorder_tripos H J φ)
                 (interpret_form_preorder_tripos H J ψ)).
      }
      etrans.
      {
        apply maponpaths.
        exact IHψ.
      }
      etrans.
      {
        apply maponpaths_2.
        exact IHφ.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_impl
                 H
                 (interpret_form_preorder_tripos H J φ)
                 (interpret_form_preorder_tripos H J ψ)).
      }
      etrans.
      {
        apply maponpaths.
        exact IHψ.
      }
      etrans.
      {
        apply maponpaths_2.
        exact IHφ.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_forall
                 H
                 (interpret_form_preorder_tripos H J φ)).
      }
      etrans.
      {
        apply maponpaths.
        exact IHφ.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_exists
                 H
                 (interpret_form_preorder_tripos H J φ)).
      }
      etrans.
      {
        apply maponpaths.
        exact IHφ.
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_equal
                 H
                 (interpret_tm_preorder_tripos H J t₁)
                 (interpret_tm_preorder_tripos H J t₂)).
      }
      cbn.
      rewrite !interpret_tm_completion.
      apply idpath.
    - etrans.
      {
        apply to_completion_subst.
      }
      revert t₁.
      use setquotunivprop'.
      {
        intro.
        apply (isaset_hyperdoctrine_formula (H := Hc)).
      }
      intro t₁.
      revert t₂.
      use setquotunivprop'.
      {
        intro.
        apply (isaset_hyperdoctrine_formula (H := Hc)).
      }
      intro t₂.
      simpl.
      apply idpath.
  Qed.

  (** * 3. Validity in the completion *)
  Definition validity_completion
             {Γ : Ty B}
             (φ : Form Γ)
             (p : preorder_tripos_nats_validity H J φ)
    : weak_tripos_nats_validity Hc J φ.
  Proof.
    unfold weak_tripos_nats_validity.
    unfold preorder_tripos_nats_validity in p.
    pose (to_completion_proof H p) as q.
    rewrite interpret_form_completion in q.
    rewrite to_completion_truth in q.
    exact q.
  Qed.
End CompletionInterpretation.
