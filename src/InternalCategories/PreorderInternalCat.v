(**

 Preorders give rise to internal categories

 We show that every preorder induces an internal category in the category of sets. We
 also look at the externalisation and we show that the externalisation is univalent
 if we start with a poset.

 Content
 1. The total preorder
 2. The internal category from a preorder
 3. The externalisation

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Univalence.
Require Import UniMath.CategoryTheory.DisplayedCats.Isos.
Require Import UniMath.CategoryTheory.Limits.Pullbacks.
Require Import UniMath.CategoryTheory.Categories.HSET.All.

Require Import InternalCategories.InternalCat.
Require Import SplitFibration.SplitDispSetCat.
Require Import SplitFibration.Externalisation.

Local Open Scope cat.

Section PreOrderToInternalCat.
  Context (X : PreorderedSet).

  Local Notation "x ≤ y" := (PreorderedSetRelation X x y).

  (** * 1. The total preorder *)
  Definition total_preorder
    : hSet
    := (∑ (x : setdirprod X X), hProp_to_hSet (pr1 x ≤ pr2 x))%set.

  Definition total_preorder_pr1
             (x : total_preorder)
    : X
    := pr11 x.

  Definition total_preorder_pr2
             (x : total_preorder)
    : X
    := pr21 x.

  Definition total_preorder_le
             (x : total_preorder)
    : total_preorder_pr1 x ≤ total_preorder_pr2 x
    := pr2 x.

  Proposition total_preorder_eq
              {x y : total_preorder}
              (p : total_preorder_pr1 x = total_preorder_pr1 y)
              (q : total_preorder_pr2 x = total_preorder_pr2 y)
    : x = y.
  Proof.
    use subtypePath_prop.
    use pathsdirprod.
    - exact p.
    - exact q.
  Qed.

  (** * 2. The internal category from a preorder *)
  Definition preorder_to_internal_cat_diag
    : internal_cat_diag HSET.
  Proof.
    use make_internal_cat_diag.
    - exact (X : hSet).
    - exact total_preorder.
    - exact (λ x, total_preorder_pr1 x).
    - exact (λ x, total_preorder_pr2 x).
  Defined.

  Definition preorder_to_internal_cat_id_comp
    : internal_cat_id_comp PullbacksHSET preorder_to_internal_cat_diag.
  Proof.
    split.
    - simple refine (_ ,, _ ,, _).
      + cbn.
        refine (λ x, (x ,, x) ,, _).
        apply preorder_refl.
      + cbn.
        apply idpath.
      + cbn.
        apply idpath.
    - simple refine (_ ,, _ ,, _).
      + refine (λ x, (total_preorder_pr1 (pr11 x) ,, total_preorder_pr2 (pr21 x)) ,, _).
        abstract
          (refine (preorder_trans (total_preorder_le (pr11 x)) _) ;
           refine (preorder_trans _ (total_preorder_le (pr21 x))) ;
           use preorder_eq_to_refl ;
           exact (pr2 x)).
      + cbn.
        apply idpath.
      + cbn.
        apply idpath.
  Defined.      
        
  Definition preorder_to_internal_cat_data
    : internal_cat_data PullbacksHSET.
  Proof.
    use make_internal_cat_data.
    - exact preorder_to_internal_cat_diag.
    - exact preorder_to_internal_cat_id_comp.
  Defined.

  Proposition preorder_to_internal_cat_axioms
    : disp_cat_axioms SET (internal_cat_disp_cat_data preorder_to_internal_cat_data).
  Proof.
    use make_internal_cat_axioms.
    - intros Γ x y f.
      use internal_morphism_eq.
      use funextsec.
      intro w.
      use total_preorder_eq.
      + cbn.
        exact (!(eqtohomot (internal_morphism_dom f) w)).
      + cbn.
        apply idpath.
    - intros Γ x y f.
      use internal_morphism_eq.
      use funextsec.
      intro w.
      use total_preorder_eq.
      + cbn.
        apply idpath.
      + cbn.
        exact (!(eqtohomot (internal_morphism_cod f) w)).
    - intros Γ x₁ x₂ x₃ x₄ f₁ f₂ f₃.
      use internal_morphism_eq.
      use funextsec.
      intro w.
      use total_preorder_eq.
      + cbn.
        apply idpath.
      + cbn.
        apply idpath.
  Qed.
    
  Definition preorder_to_internal_cat
    : internal_cat PullbacksHSET.
  Proof.
    use make_internal_cat.
    - exact preorder_to_internal_cat_data.
    - exact preorder_to_internal_cat_axioms.
  Defined.

  (** * 3. The externalisation *)
  Definition externalisation_preorder
    : split_disp_setcat HSET
    := externalisation_internal_cat _ preorder_to_internal_cat.
  
  Definition locally_propositional_externalisation_preorder
    : locally_propositional externalisation_preorder.
  Proof.
    intros Γ₁ Γ₂ s P Q.
    cbn in P, Q ; simpl.
    unfold internal_morphism_over.
    use isaproptotal2.
    - intro.
      use isapropdirprod.
      + use impred_isaset.
        intro.
        cbn.
        apply setproperty.
      + use impred_isaset.
        intro.
        cbn.
        apply setproperty.
    - cbn.
      intros f₁ f₂ (p₁ & p₂) (q₁ & q₂).
      use funextsec.
      intro γ.
      use total_preorder_eq.
      + exact (eqtohomot p₁ γ @ !(eqtohomot q₁ γ)).
      + exact (eqtohomot p₂ γ @ !(eqtohomot q₂ γ)).
  Qed.

  Proposition to_externalisation_preorder_mor
              {Γ₁ Γ₂ : hSet}
              (s : Γ₁ → Γ₂)
              (P : externalisation_preorder Γ₁)
              (Q : externalisation_preorder Γ₂)
              (p : ∏ (γ : Γ₁), P γ ≤ Q(s γ))
    : P -->[ s ] Q.
  Proof.
    use make_internal_morphism_over.
    - exact (λ γ, (P γ ,, Q (s γ)) ,, p γ).
    - cbn.
      apply idpath.
    - cbn.
      apply idpath.
  Qed.

  Proposition to_externalisation_mor_to_preorder
              {Γ₁ Γ₂ : hSet}
              {s : Γ₁ → Γ₂}
              {P : externalisation_preorder Γ₁}
              {Q : externalisation_preorder Γ₂}
              (p : P -->[ s ] Q)
              (γ : Γ₁)
    : P γ ≤ Q(s γ).
  Proof.
    refine (preorder_trans
              _
              (preorder_trans
                 (pr2 (internal_morphism_over_to_mor p γ))
                 _)).
    - use preorder_eq_to_refl.
      exact (!(eqtohomot (internal_morphism_over_dom p) γ)).
    - use preorder_eq_to_refl.
      exact (eqtohomot (internal_morphism_over_cod p) γ).
  Qed.

  Proposition is_univalent_externalisation_poset
              (H : isantisymm (PreorderedSetRelation X))
    : is_univalent_disp externalisation_preorder.
  Proof.
    use is_univalent_disp_from_fibers.
    intros Γ P Q.
    use isweqimplimpl.
    - intro f.
      use funextsec.
      intro w.
      apply H.
      + exact (to_externalisation_mor_to_preorder f w).
      + exact (to_externalisation_mor_to_preorder (pr12 f) w).
    - use impred_isaset.
      intro.
      cbn.
      apply setproperty.
    - use isaproptotal2.
      {
        intro.
        apply isaprop_is_z_iso_disp.
      }
      intros.
      apply locally_propositional_externalisation_preorder.
  Qed.
End PreOrderToInternalCat.
