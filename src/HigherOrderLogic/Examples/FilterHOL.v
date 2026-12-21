(**

 Higher-order logic in the filter quotient

 If we have a weak tripos together with a filter, we can take the filter quotient. In
 this file we reduce the internal logic of the filter quotient using the given weak
 tripos and filter. Among others, we show that an axiom holds in the filter quotient
 if the corresponding statement is in the filter.

 Content
 1. Interpretation of terms
 2. Map to the completion
 3. Validity in the filter quotient
 4. Validity in filter quotients of completions

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.OrderTheory.Lattice.Lattice.
Require Import UniMath.OrderTheory.Lattice.Bounded.
Require Import UniMath.OrderTheory.Lattice.Filters.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Functors.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FilterTripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Construction.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Naturals.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.FilterCompletion.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.
Require Import HigherOrderLogic.PreorderTriposInterpretation.
Require Import HigherOrderLogic.CompletionInterpretation.
Require Import HigherOrderLogic.TriposToTopos.Interpretation.
Require Import HigherOrderLogic.TriposToTopos.Translation.
Require Import HigherOrderLogic.TriposToTopos.Correctness.
Require Import HigherOrderLogic.WeakTriposInterpretation.

Local Open Scope hd.

Section HOLFilterQuotient.
  Context {H : weak_tripos_with_nats}
          (Φ : first_order_hyperdoctrine_filter H).

  Let H' : first_order_preorder_hyperdoctrine
    := first_order_preorder_hyperdoctrine_filter_quotient Φ.
  Let HΦ : weak_tripos_with_nats
    := weak_tripos_with_nats_filter_quotient Φ.

  Local Notation "⦃ t ⦄" := (interpret_tm_weak_tripos H (λ z, z) t).
  Local Notation "⦃ t ⦄Φ" := (interpret_tm_weak_tripos HΦ (λ z, z) t).
  Local Notation "⟦ φ ⟧" := (interpret_form_weak_tripos H (λ z, z) φ).
  Local Notation "⟦ φ ⟧Φ" := (interpret_form_weak_tripos HΦ (λ z, z) φ).
  
  Let FF
    : disp_functor
        (functor_identity _)
        (hyperdoctrine_formula_disp_cat H')
        (hyperdoctrine_formula_disp_cat HΦ)
    := hyperdoctrine_completion_disp_cat_functor
         (hyperdoctrine_formula_disp_cat H')
         (locally_propositional_preorder_hyperdoctrine H').

  #[local] Opaque FF.

  (** * 1. Interpretation of terms *)
  Proposition interpret_term_filter_quotient
              {Γ A : Ty (ty H)}
              (t : Tm Γ A)
    : ⦃ t ⦄ = ⦃ t ⦄Φ.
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

  (** * 2. Map to the completion *)
  Definition to_completion_form_filter_quotient
             {Γ : Ty (ty H)}
             (φ : Form Γ)
    : FF _ (⟦ φ ⟧) = ⟦ φ ⟧Φ.
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ A φ IHφ | Γ A φ IHφ
                   | Γ A t₁ t₂
                   | Γ A t₁ t₂ ].
    - rewrite to_completion_truth.
      simpl.
      apply idpath.
    - rewrite to_completion_false.
      simpl.
      apply idpath.
    - simpl.
      etrans.
      {
        exact (to_completion_conj H' (⟦ φ ⟧) (⟦ ψ ⟧)).
      }
      refine (!_).
      etrans.
      {
        apply maponpaths_2.
        exact (!IHφ).
      }
      etrans.
      {
        apply maponpaths.
        exact (!IHψ).
      }
      apply idpath.
    - simpl.
      etrans.
      {
        exact (to_completion_disj H' (⟦ φ ⟧) (⟦ ψ ⟧)).
      }
      refine (!_).
      etrans.
      {
        apply maponpaths_2.
        exact (!IHφ).
      }
      etrans.
      {
        apply maponpaths.
        exact (!IHψ).
      }
      apply idpath.
    - simpl.
      etrans.
      {
        exact (to_completion_impl H' (⟦ φ ⟧) (⟦ ψ ⟧)).
      }
      refine (!_).
      etrans.
      {
        apply maponpaths_2.
        exact (!IHφ).
      }
      etrans.
      {
        apply maponpaths.
        exact (!IHψ).
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_forall H' (⟦ φ ⟧)).
      }
      refine (!_).
      etrans.
      {
        exact (maponpaths (λ z, ∀h z) (!IHφ)).
      }
      apply idpath.
    - etrans.
      {
        exact (to_completion_exists H' (⟦ φ ⟧)).
      }
      refine (!_).
      etrans.
      {
        exact (maponpaths (λ z, ∃h z) (!IHφ)).
      }
      apply idpath.
    - simpl.
      etrans.
      {
        refine (_ @ to_completion_equal H' ⦃ t₁ ⦄ ⦃ t₂ ⦄).
        apply maponpaths.
        cbn.
        hypersimplify.
        rewrite top_conj.
        apply idpath.
      }
      rewrite !interpret_term_filter_quotient.
      apply idpath.
    - simpl.
      rewrite !interpret_term_filter_quotient.
      etrans.
      {
        apply (to_completion_subst H').
      }
      etrans.
      {
        apply maponpaths_2.
        apply maponpaths.
        refine (!(hyperdoctrine_id_subst _) @ _).
        apply maponpaths.
        apply hyperdoctrine_pair_eta.
      }
      simpl.
      apply idpath.
  Qed.

  (** * 3. Validity in the filter quotient *)
  Definition filter_quotient_tripos_validity
             {Γ : TyF (ty H)}
             (φ : FormF Γ)
             (p : Φ (∀h (⟦ tripos_to_topos_def (ty H) Γ ⟧
                         ⇒
                         ⟦ tripos_to_topos_Form (ty H) φ ⟧) [ π₂ (tm_var _) ]))
    : HΦ ⊨ φ.
  Proof.
    use tripos_to_topos_soundness.
    unfold weak_tripos_nats_validity.
    assert (mor_disp
              (D := hyperdoctrine_formula_disp_cat H')
              ⊤
              (⟦ tripos_to_topos_def (ty H) Γ ⇒ tripos_to_topos_Form (ty H) φ ⟧)%hol
              (tm_var _))
      as q.
    {
      refine (first_order_hyperdoctrine_filter_upwards Φ _ p).
      use forall_intro.
      use impl_intro.
      use weaken_left.
      hypersimplify.
      refine (hyperdoctrine_cut _ _).
      {
        refine (forall_elim (hyperdoctrine_hyp _) _).
        exact (π₂ (tm_var _)).
      }
      simpl.
      hypersimplify.
      apply hyperdoctrine_hyp.
    }
    pose (♯FF q)%mor_disp as r.
    rewrite to_completion_truth in r.
    rewrite to_completion_form_filter_quotient in r.
    exact r.
  Qed.

  Definition filter_quotient_tripos_validity_closed
             (φ : FormF 𝟙%holF)
             (p : Φ (⟦ tripos_to_topos_Form (ty H) φ ⟧))
    : HΦ ⊨ φ.
  Proof.
    use filter_quotient_tripos_validity.
    cbn.
    refine (first_order_hyperdoctrine_filter_upwards Φ _ p).
    use forall_intro.
    hypersimplify.
    use impl_intro.
    use weaken_left.
    rewrite (hyperdoctrine_unit_eta (π₁ _)).
    rewrite (hyperdoctrine_unit_eta (π₂ _)).
    apply hyperdoctrine_hyp.
  Qed.
End HOLFilterQuotient.

Section PreorderHOLFilterQuotient.
  Context {H : preorder_tripos_with_nats}
          (Φ : first_order_preorder_hyperdoctrine_filter H).

  Let Hc : weak_tripos_with_nats
    := preorder_tripos_with_nats_completion H.  

  Let Φc : first_order_hyperdoctrine_filter Hc
    := first_order_preorder_hyperdoctrine_completion_filter Φ. 

  Local Notation "⟦ φ ⟧" := (interpret_form_preorder_tripos H (λ z, z) φ).
  Local Notation "φ ⇒ ψ" := (first_order_preorder_hyperdoctrine_impl φ ψ).
  Local Notation "'∀h' φ" := (first_order_preorder_hyperdoctrine_forall φ).

  (** * 4. Validity in filter quotients of completions *)
  Definition filter_quotient_preorder_tripos_validity
             {Γ : TyF (ty H)}
             (φ : FormF Γ)
             (p : Φ (∀h (⟦ tripos_to_topos_def (ty H) Γ ⟧
                         ⇒
                         ⟦ tripos_to_topos_Form (ty H) φ ⟧) [ π₂ (tm_var _) ]))
    : weak_tripos_with_nats_filter_quotient Φc ⊨ φ.
  Proof.
    use (filter_quotient_tripos_validity Φc φ).
    refine (transportf
              (λ z, Φc z)
              _
              (to_completion_filter Φ p)).
    rewrite to_completion_forall.
    rewrite to_completion_subst.
    rewrite to_completion_impl.
    rewrite !interpret_form_completion.
    apply idpath.
  Qed.
  
  Definition filter_quotient_preorder_tripos_validity_closed
             (φ : FormF 𝟙%holF)
             (p : Φ (⟦ tripos_to_topos_Form (ty H) φ ⟧))
    : weak_tripos_with_nats_filter_quotient Φc ⊨ φ.
  Proof.
    use (filter_quotient_tripos_validity_closed Φc).
    refine (transportf
              (λ z, Φc z)
              (interpret_form_completion H (λ z, z) (tripos_to_topos_Form (ty H) φ))
              _).
    use to_completion_filter.
    exact p.
  Qed.
End PreorderHOLFilterQuotient.
