(**

 The pseudofunctor of uniform families

 Every evidenced frame `Φ` gives rise to a tripos over `Set` where formulas in context
 `Γ` are maps `Γ → Φ` and where the order (over the identity) is given as follows: given
 predicates `P : Γ → Φ` and `Q : Γ → Φ`, we say that `P ≤ Q` if there is evidence `e`
 such that `P γ →_{ e } Q γ` for all `γ : Γ`. We show that this construction is pseudo
 functorial. Specifically, we show that we have a pseudofunctor from the bicategory of
 evidenced preorders to the bicategory of split fibrations. Note that we use evidenced
 preorders rather than evidenced frame as we do not consider any connective.

 Content
 1. The split fibration of uniform families
 2. Action on morphisms
 3. Action on 2-cells
 4. The identitor
 5. The compositor
 6. The pseudofunctor of uniform families
 7. Preservation of the terminal object
 8. Preservation of binary products

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.OrderTheory.EvidencedFrame.
Require Import UniMath.OrderTheory.EvidencedFrameConstructions.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Core.TwoCategories.
Require Import UniMath.CategoryTheory.Limits.Terminal.
Require Import UniMath.CategoryTheory.Limits.BinProducts.
Require Import UniMath.CategoryTheory.DisplayedCats.Core.
Require Import UniMath.CategoryTheory.DisplayedCats.Fibrations.
Require Import UniMath.CategoryTheory.DisplayedCats.Functors.
Require Import UniMath.CategoryTheory.DisplayedCats.NaturalTransformations.
Require Import UniMath.CategoryTheory.DisplayedCats.PreservesCleaving.
Require Import UniMath.CategoryTheory.DisplayedCats.Examples.EvidencedFramePredicates.
Require Import UniMath.CategoryTheory.Categories.EvidencedFrameTwoCat.
Require Import UniMath.CategoryTheory.Categories.HSET.All.
Require Import UniMath.Bicategories.Core.Bicat.
Require Import UniMath.Bicategories.Core.Strictness.
Require Import UniMath.Bicategories.Core.EquivToAdjequiv.
Require Import UniMath.Bicategories.Core.Examples.EvidencedFrameBicat.
Require Import UniMath.Bicategories.Morphisms.Adjunctions.
Require Import UniMath.Bicategories.Limits.Final.
Require Import UniMath.Bicategories.Limits.Products.
Require Import UniMath.Bicategories.PseudoFunctors.Display.PseudoFunctorBicat.
Require Import UniMath.Bicategories.PseudoFunctors.PseudoFunctor.
Import PseudoFunctor.Notations.
Require Import UniMath.Bicategories.PseudoFunctors.Preservation.Preservation.

Require Import PseudoFunctorPreservation.
Require Import SplitFibration.SplitDispSetCat.
Require Import SplitFibration.TwoCatSplitDispSetCat.
Require Import SplitFibration.TerminalSplitFib.
Require Import SplitFibration.BinProductSplitFib.
Require Import SplitFibration.BicatSplitDispSetCat.

Local Open Scope cat.

(** * 1. The split fibration of uniform families *)
Definition uniform_families_split_disp_set_cat
           (Φ : evidenced_preorder)
  : split_disp_setcat SET.
Proof.
  use make_split_disp_setcat.
  - exact (evidenced_preorder_to_disp_cat Φ).
  - exact (cleaving_evidenced_preorder_to_disp_cat Φ).
  - exact (is_split_cleaving_evidenced_preorder_to_disp_cat Φ).
Defined.

(** * 2. Action on morphisms *)
Definition uniform_families_disp_functor_data
           {Φ Ψ : evidenced_preorder}
           (F : evidenced_preorder_morphism Φ Ψ)
  : disp_functor_data
      (functor_identity _)
      (evidenced_preorder_to_disp_cat Φ)
      (evidenced_preorder_to_disp_cat Ψ).
Proof.
  simple refine (_ ,, _).
  - exact (λ (Γ : hSet) (P : Γ → Φ) (γ : Γ), F (P γ)).
  - abstract
      (refine (λ (Γ₁ Γ₂ : hSet) (P : Γ₁ → Φ) (Q : Γ₂ → Φ) (s : Γ₁ → Γ₂), _) ;
       use factor_through_squash_hProp ;
       intros (e & p) ;
       use (evidence_for_evidenced_preorder_morphism_functor F e) ;
       intros fe q ;
       use hinhpr ;
       refine (fe ,, _) ;
       cbn ;
       intros γ ;
       apply q ;
       apply p).
Defined.

Definition uniform_families_disp_functor
           {Φ Ψ : evidenced_preorder}
           (F : evidenced_preorder_morphism Φ Ψ)
  : disp_functor
      (functor_identity _)
      (evidenced_preorder_to_disp_cat Φ)
      (evidenced_preorder_to_disp_cat Ψ).
Proof.
  simple refine (_ ,, _).
  - exact (uniform_families_disp_functor_data F).
  - abstract
      (split ; intros ; apply propproperty).
Defined.

Proposition preserves_cleaving_uniform_families_disp_functor
            {Φ Ψ : evidenced_preorder}
            (F : evidenced_preorder_morphism Φ Ψ)
  : preserves_cleaving
      (uniform_families_split_disp_set_cat Φ)
      (uniform_families_split_disp_set_cat Ψ)
      (uniform_families_disp_functor F).
Proof.
  refine (λ (Γ₁ Γ₂ : hSet) (s : Γ₁ → Γ₂) (P : Γ₂ → Φ), _).
  simple refine (_ ,, _).
  - cbn.
    apply idpath.
  - apply propproperty.
Qed.
    
Definition uniform_families_split_disp_functor
           {Φ Ψ : evidenced_preorder}
           (F : evidenced_preorder_morphism Φ Ψ)
  : split_disp_functor
      (uniform_families_split_disp_set_cat Φ)
      (uniform_families_split_disp_set_cat Ψ).
Proof.
  use make_split_disp_functor.
  - exact (uniform_families_disp_functor F).
  - exact (preserves_cleaving_uniform_families_disp_functor F).
Defined.

(** * 3. Action on 2-cells *)
Definition uniform_families_disp_nat_trans
           {Φ Ψ : evidenced_preorder}
           {F G : evidenced_preorder_morphism Φ Ψ}
           (p : evidenced_preorder_morphism_le F G)
  : disp_nat_trans
      (nat_trans_id _)
      (uniform_families_disp_functor F)
      (uniform_families_disp_functor G).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) (P : Γ → Φ), _).
    revert p.
    use factor_through_squash_hProp.
    intros (e & p).
    use hinhpr.
    refine (e ,, _).
    cbn.
    intros γ.
    exact (p (P γ)).
  - intro ; intros.
    apply propproperty.
Qed.

(** * 4. The identitor *)
Definition uniform_families_identitor
           (Φ : evidenced_preorder)
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_identity _)
      (uniform_families_split_disp_functor
         (id_evidenced_preorder_morphism Φ)).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) (P : Γ → Φ), _).
    use (evidence_preorder_for_id Φ).
    intros e p.
    use hinhpr.
    refine (e ,, _).
    cbn.
    intros γ.
    apply p.
  - intro ; intros.
    apply propproperty.
Qed.

Definition uniform_families_identitor_inv
           (Φ : evidenced_preorder)
  : disp_nat_trans
      (nat_trans_id _)
      (uniform_families_split_disp_functor
         (id_evidenced_preorder_morphism Φ))
      (disp_functor_identity _).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) (P : Γ → Φ), _).
    use (evidence_preorder_for_id Φ).
    intros e p.
    use hinhpr.
    refine (e ,, _).
    cbn.
    intros γ.
    apply p.
  - intro ; intros.
    apply propproperty.
Qed.

(** * 5. The compositor *)
Definition uniform_families_compositor
           {Φ₁ Φ₂ Φ₃ : evidenced_preorder}
           (F : evidenced_preorder_morphism Φ₁ Φ₂)
           (G : evidenced_preorder_morphism Φ₂ Φ₃)
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_composite
         (uniform_families_disp_functor F)
         (uniform_families_disp_functor G))
      (uniform_families_disp_functor (comp_evidenced_preorder_morphism F G)).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) (P : Γ → Φ₁), _).
    use (evidence_preorder_for_id Φ₃).
    intros e p.
    use hinhpr.
    refine (e ,, _).
    cbn.
    intros γ.
    apply p.
  - intro ; intros.
    apply propproperty.
Qed.

Definition uniform_families_compositor_inv
           {Φ₁ Φ₂ Φ₃ : evidenced_preorder}
           (F : evidenced_preorder_morphism Φ₁ Φ₂)
           (G : evidenced_preorder_morphism Φ₂ Φ₃)
  : disp_nat_trans
      (nat_trans_id _)
      (uniform_families_disp_functor (comp_evidenced_preorder_morphism F G))
      (disp_functor_composite
         (uniform_families_disp_functor F)
         (uniform_families_disp_functor G)).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) (P : Γ → Φ₁), _).
    use (evidence_preorder_for_id Φ₃).
    intros e p.
    use hinhpr.
    refine (e ,, _).
    cbn.
    intros γ.
    apply p.
  - intro ; intros.
    apply propproperty.
Qed.

(** * 6. The pseudofunctor of uniform families *)
Definition uniform_families_psfunctor_data
  : psfunctor_data
      strict_bicat_evidenced_preorder
      (strict_bicat_of_split_disp_setcat SET).
Proof.
  use make_psfunctor_data.
  - exact uniform_families_split_disp_set_cat.
  - exact (λ _ _ F, uniform_families_split_disp_functor F).
  - exact (λ _ _ _ _ p, uniform_families_disp_nat_trans p).
  - exact uniform_families_identitor.
  - exact (λ _ _ _ F G, uniform_families_compositor F G).
Defined.

Definition uniform_families_invertible_cells
  : invertible_cells uniform_families_psfunctor_data.
Proof.
  split.
  - intros Φ.
    use make_is_invertible_2cell.
    + apply uniform_families_identitor_inv.
    + apply disp_nat_trans_eq.
      intros.
      apply locally_propositional_evidenced_preorder_to_disp_cat.
    + apply disp_nat_trans_eq.
      intros.
      apply locally_propositional_evidenced_preorder_to_disp_cat.
  - intros Φ₁ Φ₂ Φ₃ F G.
    use make_is_invertible_2cell.
    + apply uniform_families_compositor_inv.
    + apply disp_nat_trans_eq.
      intros.
      apply locally_propositional_evidenced_preorder_to_disp_cat.
    + apply disp_nat_trans_eq.
      intros.
      apply locally_propositional_evidenced_preorder_to_disp_cat.
Qed.

Definition uniform_families_psfunctor
  : psfunctor
      strict_bicat_evidenced_preorder
      (strict_bicat_of_split_disp_setcat SET).
Proof.
  use make_psfunctor.
  - exact uniform_families_psfunctor_data.
  - abstract
      (repeat split ;
       intro ; intros ;
       apply disp_nat_trans_eq ;
       intros ;
       apply locally_propositional_evidenced_preorder_to_disp_cat).
  - exact uniform_families_invertible_cells.
Defined.

(** * 7. Preservation of the terminal object *)
Definition uniform_families_terminal_disp_functor_data
  : disp_functor_data
      (functor_identity _)
      (terminal_split_disp_setcat HSET)
      (uniform_families_split_disp_set_cat unit_evidenced_preorder).
Proof.
  simple refine (_ ,, _).
  - exact (λ _ _ _, tt).
  - abstract
      (refine (λ (Γ₁ Γ₂ : hSet) _ _ f _, _) ;
       use hinhpr ;
       exact (tt ,, (λ _, tt))).
Defined.

Definition uniform_families_terminal_disp_functor
  : disp_functor
      (functor_identity _)
      (terminal_split_disp_setcat HSET)
      (uniform_families_split_disp_set_cat unit_evidenced_preorder).
Proof.
  simple refine (_ ,, _).
  - exact uniform_families_terminal_disp_functor_data.
  - abstract
      (split ; intros ; apply locally_propositional_evidenced_preorder_to_disp_cat).
Defined.

Proposition preserves_cleaving_uniform_families_terminal_disp_functor
  : preserves_cleaving
      (terminal_split_disp_setcat SET)
      (uniform_families_split_disp_set_cat unit_evidenced_preorder)
      uniform_families_terminal_disp_functor.
Proof.
  refine (λ (Γ₁ Γ₂ : hSet) (s : Γ₁ → Γ₂) _, _).
  simple refine (_ ,, _).
  - cbn.
    apply idpath.
  - apply locally_propositional_evidenced_preorder_to_disp_cat.
Qed.

Definition uniform_families_terminal_split_disp_functor
  : split_disp_functor
      (terminal_split_disp_setcat HSET)
      (uniform_families_split_disp_set_cat unit_evidenced_preorder).
Proof.
  use make_split_disp_functor.
  - exact uniform_families_terminal_disp_functor.
  - exact preserves_cleaving_uniform_families_terminal_disp_functor.
Defined.

Definition preserves_bifinal_uniform_families_unit
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_identity _)
      (disp_functor_composite
         (disp_functor_to_terminal_disp_cat
            (evidenced_preorder_to_disp_cat unit_evidenced_preorder))
         uniform_families_terminal_disp_functor).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) _, _).
    use hinhpr.
    cbn.
    exact (tt ,, (λ _, tt)).
  - intro ; intros.
    apply locally_propositional_evidenced_preorder_to_disp_cat.
Qed.

Definition preserves_bifinal_uniform_families_unit_inv
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_composite
         (disp_functor_to_terminal_disp_cat
            (evidenced_preorder_to_disp_cat unit_evidenced_preorder))
         uniform_families_terminal_disp_functor)
      (disp_functor_identity _).
Proof.
  simple refine (_ ,, _).
  - refine (λ (Γ : hSet) _, _).
    use hinhpr.
    cbn.
    exact (tt ,, (λ _, tt)).
  - intro ; intros.
    apply locally_propositional_evidenced_preorder_to_disp_cat.
Qed.

Definition preserves_bifinal_uniform_families_counit
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_composite
         uniform_families_terminal_disp_functor
         (disp_functor_to_terminal_disp_cat
            (evidenced_preorder_to_disp_cat unit_evidenced_preorder)))
      (disp_functor_identity _).
Proof.
  simple refine (_ ,, _).
  - exact (λ _ _, tt).
  - intro ; intros.
    apply isapropunit.
Qed.

Definition preserves_bifinal_uniform_families_counit_inv
  : disp_nat_trans
      (nat_trans_id _)
      (disp_functor_identity _)
      (disp_functor_composite
         uniform_families_terminal_disp_functor
         (disp_functor_to_terminal_disp_cat
            (evidenced_preorder_to_disp_cat unit_evidenced_preorder))).
Proof.
  simple refine (_ ,, _).
  - exact (λ _ _, tt).
  - intro ; intros.
    apply isapropunit.
Qed.

Definition preserves_bifinal_uniform_families_psfunctor                
  : preserves_bifinal uniform_families_psfunctor.
Proof.
  use psfunctor_preserves_final_chosen.
  - exact bifinal_obj_evidenced_preorder.
  - exact (bifinal_bicat_of_split_disp_setcat SET).
  - use equiv_to_adjequiv.
    simple refine (_ ,, _).
    + simple refine (_ ,, _ ,, _).
      * exact uniform_families_terminal_split_disp_functor.
      * exact preserves_bifinal_uniform_families_unit.
      * exact preserves_bifinal_uniform_families_counit.
    + split.
      * use make_is_invertible_2cell.
        ** exact preserves_bifinal_uniform_families_unit_inv.
        ** abstract
            (apply disp_nat_trans_eq ;
             intros ;
             apply locally_propositional_evidenced_preorder_to_disp_cat).
        ** abstract
            (apply disp_nat_trans_eq ;
             intros ;
             apply locally_propositional_evidenced_preorder_to_disp_cat).
      * use make_is_invertible_2cell.
        ** exact preserves_bifinal_uniform_families_counit_inv.
        ** abstract
            (apply disp_nat_trans_eq ;
             intros ;
             apply isapropunit).
        ** abstract
            (apply disp_nat_trans_eq ;
             intros ;
             apply isapropunit).
Defined.

(** * 8. Preservation of binary products *)
Section PreservesProd.
  Context (Φ Ψ : evidenced_preorder).

  Definition uniform_failies_binprod_disp_functor_data
    : disp_functor_data
        (functor_identity _)
        (prod_split_disp_setcat
           (uniform_families_split_disp_set_cat Φ)
           (uniform_families_split_disp_set_cat Ψ))
        (uniform_families_split_disp_set_cat
           (prod_evidenced_preorder Φ Ψ)).
  Proof.
    simple refine (_ ,, _).
    - exact (λ Γ PQ γ, pr1 PQ γ ,, pr2 PQ γ).
    - abstract
        (refine (λ (Γ₁ Γ₂ : hSet)
                   (PQ₁ : (Γ₁ → Φ) × (Γ₁ → Ψ))
                   (PQ₂ : (Γ₂ → Φ) × (Γ₂ → Ψ))
                   (s : Γ₁ → Γ₂), _) ;
         intros (p & q) ;
         revert p ;
         use factor_through_squash_hProp ;
         intros (e₁ & p) ;
         revert q ;
         use factor_through_squash_hProp ;
         intros (e₂ & q) ;
         use hinhpr ;
         refine ((e₁ ,, e₂) ,, _) ;
         cbn ;
         intros γ ;
         exact (p γ ,, q γ)).
  Defined.    
  
  Definition uniform_failies_binprod_disp_functor
    : disp_functor
        (functor_identity _)
        (prod_split_disp_setcat
           (uniform_families_split_disp_set_cat Φ)
           (uniform_families_split_disp_set_cat Ψ))
        (uniform_families_split_disp_set_cat
           (prod_evidenced_preorder Φ Ψ)).
  Proof.
    simple refine (_ ,, _).
    - exact uniform_failies_binprod_disp_functor_data.
    - abstract
        (split ;
         intros ;
         apply locally_propositional_evidenced_preorder_to_disp_cat).
  Defined.

  Proposition preserves_cleaving_uniform_failies_binprod_split_disp_functor
    : preserves_cleaving
        (prod_split_disp_setcat
           (uniform_families_split_disp_set_cat Φ)
           (uniform_families_split_disp_set_cat Ψ))
        (uniform_families_split_disp_set_cat (prod_evidenced_preorder Φ Ψ))
        uniform_failies_binprod_disp_functor.
  Proof.
    refine (λ (Γ₁ Γ₂ : hSet) (s : Γ₁ → Γ₂) P, _).
    simple refine (_ ,, _).
    - cbn.
      apply idpath.
    - apply locally_propositional_evidenced_preorder_to_disp_cat.
  Qed.    
  
  Definition uniform_failies_binprod_split_disp_functor
    : split_disp_functor
        (prod_split_disp_setcat
           (uniform_families_split_disp_set_cat Φ)
           (uniform_families_split_disp_set_cat Ψ))
        (uniform_families_split_disp_set_cat
           (prod_evidenced_preorder Φ Ψ)).
    Proof.
      use make_split_disp_functor.
      - exact uniform_failies_binprod_disp_functor.
      - exact preserves_cleaving_uniform_failies_binprod_split_disp_functor.
    Defined.

    Definition uniform_failies_binprod_split_disp_functor_unit
      : disp_nat_trans
          (nat_trans_id _)
          (disp_functor_identity _)
          (disp_functor_composite
             (prod_disp_functor
                (uniform_families_disp_functor (pr1_evidenced_preorder_morphism Φ Ψ))
                (uniform_families_disp_functor (pr2_evidenced_preorder_morphism Φ Ψ)))
             uniform_failies_binprod_disp_functor).
    Proof.
      simple refine (_ ,, _).
      - intros Γ P.
        use (evidence_preorder_for_id Φ).
        intros e₁ p₁.
        use (evidence_preorder_for_id Ψ).
        intros e₂ p₂.
        use hinhpr.
        refine ((e₁ ,, e₂) ,, _).
        intros γ.
        split.
        + apply p₁.
        + apply p₂.
      - abstract
          (cbn ;
           intro ; intros ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
    Qed.

    Definition uniform_failies_binprod_split_disp_functor_unit_inv
      : disp_nat_trans
          (nat_trans_id _)
          (disp_functor_composite
             (prod_disp_functor
                (uniform_families_disp_functor (pr1_evidenced_preorder_morphism Φ Ψ))
                (uniform_families_disp_functor (pr2_evidenced_preorder_morphism Φ Ψ)))
             uniform_failies_binprod_disp_functor)
          (disp_functor_identity _).
    Proof.
      simple refine (_ ,, _).
      - intros Γ P.
        use (evidence_preorder_for_id Φ).
        intros e₁ p₁.
        use (evidence_preorder_for_id Ψ).
        intros e₂ p₂.
        use hinhpr.
        refine ((e₁ ,, e₂) ,, _).
        intros γ.
        split.
        + apply p₁.
        + apply p₂.
      - abstract
          (cbn ;
           intro ; intros ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
    Qed.

    Definition uniform_failies_binprod_split_disp_functor_counit
      : disp_nat_trans
          (nat_trans_id _)
          (disp_functor_composite
             uniform_failies_binprod_disp_functor
             (prod_disp_functor
                (uniform_families_disp_functor (pr1_evidenced_preorder_morphism Φ Ψ))
                (uniform_families_disp_functor (pr2_evidenced_preorder_morphism Φ Ψ))))
          (disp_functor_identity _).
    Proof.
      simple refine (_ ,, _).
      - intros Γ P.
        split.
        + use (evidence_preorder_for_id Φ).
          intros e p.
          use hinhpr.
          refine (e ,, _).
          cbn.
          intro.
          apply p.
        + use (evidence_preorder_for_id Ψ).
          intros e p.
          use hinhpr.
          refine (e ,, _).
          cbn.
          intro.
          apply p.
      - abstract
          (cbn ;
           intro ; intros ;
           apply isapropdirprod ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
    Qed.

    Definition uniform_failies_binprod_split_disp_functor_counit_inv
      : disp_nat_trans
          (nat_trans_id _)
          (disp_functor_identity _)
          (disp_functor_composite
             uniform_failies_binprod_disp_functor
             (prod_disp_functor
                (uniform_families_disp_functor (pr1_evidenced_preorder_morphism Φ Ψ))
                (uniform_families_disp_functor (pr2_evidenced_preorder_morphism Φ Ψ)))).
    Proof.
      simple refine (_ ,, _).
      - intros Γ P.
        split.
        + use (evidence_preorder_for_id Φ).
          intros e p.
          use hinhpr.
          refine (e ,, _).
          cbn.
          intro.
          apply p.
        + use (evidence_preorder_for_id Ψ).
          intros e p.
          use hinhpr.
          refine (e ,, _).
          cbn.
          intro.
          apply p.
      - abstract
          (cbn ;
           intro ; intros ;
           apply isapropdirprod ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
    Qed.
End PreservesProd.
  
Definition preserves_binproduct_uniform_families_psfunctor  
  : preserves_binprods uniform_families_psfunctor  .
Proof.
  use (psfunctor_preserves_binproducts
         (B₁ := evidenced_preorder_bicat_with_binprod)
         (B₂ := bicat_with_binprod_of_split_disp_setcat HSET)).
  intros Φ Ψ.
  use equiv_to_adjequiv ; cbn.
  simple refine (_ ,, _).
  - simple refine (_ ,, _ ,, _).
    + exact (uniform_failies_binprod_split_disp_functor Φ Ψ).
    + exact (uniform_failies_binprod_split_disp_functor_unit Φ Ψ).
    + exact (uniform_failies_binprod_split_disp_functor_counit Φ Ψ).
  - split.
    + use make_is_invertible_2cell.
      * exact (uniform_failies_binprod_split_disp_functor_unit_inv Φ Ψ).
      * abstract
          (use disp_nat_trans_eq ;
           intros ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
      * abstract
          (use disp_nat_trans_eq ;
           intros ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
    + use make_is_invertible_2cell.
      * exact (uniform_failies_binprod_split_disp_functor_counit_inv Φ Ψ).
      * abstract
          (use disp_nat_trans_eq ;
           intros ;
           apply isapropdirprod ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
      * abstract
          (use disp_nat_trans_eq ;
           intros ;
           apply isapropdirprod ;
           apply locally_propositional_evidenced_preorder_to_disp_cat).
Defined.
