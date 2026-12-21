(**

 Higher-order logic for assemblies

 We already showed thatt assemblies give rise to a weak tripos with natural numbers
 meaning that we can interpret a basic version of higher-order logic (without function
 types) using assemblies. In this file, we extend this interpretation to include
 function types as well.

 Content
 1. Interpretation of types
 2. Interpretation of terms
 3. Interpretation of formulas

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Require Import Basics.CombinatoryAlgebra.
Require Import Basics.BIAlgebra.
Require Import Assemblies.CatOfAssemblies.
Require Import Assemblies.AssembliesStructure.
Require Import Types.Terms.
Require Import Types.Prop.
Require Import Logic.Formulas.
Require Import Logic.Connectives.
Require Import Logic.CartesianLogic.
Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.

Local Open Scope ca.
Local Open Scope hd.
Local Open Scope assembly.

Section AssemblyHOLFunctions.
  Context (A : combinatory_algebra).

  Let H : weak_tripos_with_nats := assembly_prop_weak_tripos_with_nats A.

  (** * 1. Interpretation of types *)
  Definition interpret_ty_assembly
             (X : TyF hSet)
    : assembly A.
  Proof.
    induction X as [ b | | | X IHX | X IHX Y IHY | X IHX Y IHY ].
    - (* Base b *)
      exact (discrete_assembly A b).
    - (* 𝟙 *)
      exact (terminal_assembly A).
    - (* ℕ *)
      exact (nat_assembly A).
    - (* ℙ A *)
      exact (function_assembly
               IHX
               (discrete_assembly A (funset A hPropset))).
    - (* A₁ ×h A₂ *)
      exact (prod_assembly IHX IHY).
    - (* A₁ ⟶ A₂ *)
      exact (function_assembly IHX IHY).
  Defined.

  (** * 2. Interpretation of terms *)
  Definition interpret_raw_tm_assembly
             {Γ X : TyF hSet}
             (t : RawTmF Γ X)
    : assembly_morphism
        (interpret_ty_assembly Γ)
        (interpret_ty_assembly X).
  Proof.
    induction t as [ Γ | X₁ X₂ X₃ t₁ IHt₁ t₂ IHt₂
                   | Γ
                   | Γ X₁ X₂ t₁ IHt₁ t₂ IHt₂ | Γ X₁ X₂ t IHt | Γ X₁ X₂ t IHt
                   | Γ | Γ t IHt ].
    - (* IdF *)
      exact (id_assembly_morphism _).
    - (* SubstF *)
      exact (IHt₁ ·a IHt₂).
    - (* TTF *)
      exact (terminal_assembly_morphism (A := A) (interpret_ty_assembly Γ)).
    - (* PairF *)
      exact ⟨ IHt₁ , IHt₂ ⟩.
    - (* Pr1F *)
      exact (IHt ·a pr1_assembly_morphism _ _).
    - (* Pr2F *)
      exact (IHt ·a pr2_assembly_morphism _ _).
    - (* ZeroF *)
      exact (terminal_assembly_morphism (A := A) _ ·a nat_assembly_Z A).
    - (* SuccF *)
      exact (IHt ·a nat_assembly_S A).
  Defined.

  Proposition interpret_tmeq_assembly
              {Γ X : TyF hSet}
              {t₁ t₂ : RawTmF Γ X}
              (p : TermEqF t₁ t₂)
    : interpret_raw_tm_assembly t₁
      =
      interpret_raw_tm_assembly t₂.
  Proof.
    induction p as [ Γ X t | Γ X t₁ t₂ p IHp | Γ X t₁ t₂ t₃ p IHp q IHq
                   | X₁ X₂ X₃ s₁ s₂ t₁ t₂ p IHp q IHq
                   | Γ X₁ X₂ t₁ t₁' t₂ t₂' p IHp q IHq
                   | Γ X₁ X₂ t₁ t₁' p IHp | Γ X₁ X₂ t₁ t₁' p IHp | Γ X₁ X₂ p IHp
                   | Γ₁ Γ₂ s | Γ₁ Γ₂ s | Γ₁ Γ₂ Γ₃ X s₁ s₂ t
                   | Γ₁ Γ₂ s
                   | Γ₁ Γ₂ X₁ X₂ s t₁ t₂
                   | Γ₁ Γ₂ X₁ X₂ s t | Γ₁ Γ₂ X₁ X₂ s t
                   | Γ₁ Γ₂ s | Γ₁ Γ₂ s n
                   | Γ X₁ X₂ t₁ t₂
                   | Γ X₁ X₂ t₁ t₂
                   | Γ t
                   | Γ X₁ X₂ t ].
    - (* ReflTermEqF *)
      apply idpath.
    - (* SymTermEqF *)
      exact (!IHp).
    - (* TransTermEqF *)
      exact (IHp @ IHq).
    - (* SubstEqF *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* PairEqF *)
      simpl.
      rewrite IHp, IHq.
      apply idpath.
    - (* Pr1EqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* Pr2EqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* SuccEqF *)
      simpl.
      rewrite IHp.
      apply idpath.
    - (* IdSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* SubstIdF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* CompSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* TTSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* PairSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* Pr1SubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* Pr2SubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* ZSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* SSubstF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* PairPr1F *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* PairPr2F *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
    - (* TTEqF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply isapropunit.
    - (* PairEtaF *)
      simpl.
      use assembly_morphism_eq.
      intro ; cbn.
      apply idpath.
  Qed.

  Definition interpret_tm_assembly
             {Γ X : TyF hSet}
             (t : TmF Γ X)
    : assembly_morphism
        (interpret_ty_assembly Γ)
        (interpret_ty_assembly X).
  Proof.
    revert t.
    use (setquotuniv _ (make_hSet _ _)).
    - apply isaset_assembly_morphism.
    - exact (λ t, interpret_raw_tm_assembly t).
    - abstract
        (intros t₁ t₂ ;
         use factor_through_squash ; [ apply setproperty | ]  ;
         intro p ;
         exact (interpret_tmeq_assembly p)).
  Defined.

  (** * 3. Interpretation of formulas *)
  Definition interpret_form_assembly
             {Γ : TyF hSet}
             (φ : FormF Γ)
    : assembly_term (assembly_prop_universe_type (interpret_ty_assembly Γ)).
  Proof.
    induction φ as [ Γ | Γ
                   | Γ φ IHφ ψ IHψ | Γ φ IHφ ψ IHψ  | Γ φ IHφ ψ IHψ
                   | Γ X φ IHφ | Γ X φ IHφ
                   | Γ X t₁ t₂
                   | Γ X t₁ t₂
                   | Γ X₁ X₂ f x y ].
    - (* ⊤ *)
      exact (assembly_truth_prop _).
    - (* ⊥ *)
      exact (assembly_false_prop _).
    - (* ∧ *)
      exact (assembly_conj_prop IHφ IHψ).
    - (* ∨ *)
      exact (assembly_disj_prop IHφ IHψ).
    - (* ⇒ *)
      exact (assembly_impl_prop IHφ IHψ).
    - (* ∀h *)
      exact (assembly_forall_prop (interpret_ty_assembly X) IHφ).
    - (* ∃h *)
      exact (assembly_exists_prop (interpret_ty_assembly X) IHφ).
    - (* ≡ *)
      exact (assembly_eq_prop
               (interpret_tm_assembly t₁)
               (interpret_tm_assembly t₂)).
    - (* ∈ *)
      exact (subst_assembly_term
               ⟨ interpret_tm_assembly t₁ , interpret_tm_assembly t₂ ⟩
               (assembly_in_prop _)).
    - (* FunEq *)
      exact (assembly_eq_prop
               (⟨ interpret_tm_assembly x , interpret_tm_assembly f ⟩
                ·a eval_assembly_morphism _ _)
               (interpret_tm_assembly y)).
  Defined.
End AssemblyHOLFunctions.
