(**

 Interpretation of higher-order logic in models valued in complete Heyting algebras

 Every complete Heyting algebra gives rise to a tripos, and, via the tripos-to-topos
 construction, to a topos as well. In this file, we reduce the logic of the associated
 topos to the tripos of predicates valued in the given complete Heyting algebra. To do
 so, we use the translation of the tripos-to-topos construction, and we calculate the
 definedness predicate and equality relation in the case of complete Heyting algebras.

 Content
 1. Interpretation of basic higher-order logic
 2. Interpretation of the equality relation
 3. Interpretation of the definedness predicate
 3.1. Base types
 3.2. Unit type
 3.3. Natural numbers
 3.4. Products
 3.5. Power sets
 3.6. Function types
 4. Definedness for specific types
 5. Interpretation of higher-order logic with functions
 6. Interpretation of standard statements
 7. Interpretation of validity
 8. LEM and Boolean algebras
 9. Forcing relation

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.OrderTheory.Lattice.CompleteHeyting.
Require Import UniMath.OrderTheory.Lattice.DerivedLawsCompleteHeyting.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.DisplayedCats.Examples.HValuedPredicates.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HValuedSets.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.
Require Import HigherOrderLogic.TriposToTopos.Translation.
Require Import HigherOrderLogic.WeakTriposInterpretation.
Require Import HigherOrderLogic.TriposToTopos.Interpretation.
Require Import HigherOrderLogic.TriposToTopos.Correctness.
Require Import HigherOrderLogic.Statements.

Local Open Scope hd.
Local Open Scope heyting.

Section HOLCompleteHeyting.
  Context (Ω : complete_heyting_algebra).

  Let H : weak_tripos_with_nats := h_valued_sets_weak_tripos_with_nats Ω.

  Local Notation "[ X ]" := (interpret_ty_weak_tripos H (λ z, z) X : hSet).
  Local Notation "⦃ t ⦄" := (interpret_tm_weak_tripos H (λ z, z) t).
  Local Notation "⟦ φ ⟧" := (interpret_form_weak_tripos H (λ z, z) φ).

  (** * 1. Interpretation of basic higher-order logic *)

  (** Note: the equations below follow directly from the definition of the tripos *)
  Proposition interpret_hol_top_cha
              (Γ : Ty hSet)
    : ⟦ (⊤ : Form Γ)%hol ⟧ = λ _, ⊤.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_bot_cha
              (Γ : Ty hSet)
    : ⟦ (⊥ : Form Γ)%hol ⟧ = λ _, ⊥.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_conj_cha
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
    : ⟦ (φ ∧ ψ)%hol ⟧ = λ γ, (⟦ φ ⟧) γ ∧ (⟦ ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_disj_cha
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
    : ⟦ (φ ∨ ψ)%hol ⟧ = λ γ, (⟦ φ ⟧) γ ∨ (⟦ ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_impl_cha
              {Γ : Ty hSet}
              (φ ψ : Form Γ)
    : ⟦ (φ ⇒ ψ)%hol ⟧ = λ γ, (⟦ φ ⟧) γ ⇒ (⟦ ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_neg_cha
              {Γ : Ty hSet}
              (φ : Form Γ)
    : ⟦ (¬ φ)%hol ⟧ = λ γ, ¬ (⟦ φ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_forall_cha
              {Γ X : Ty hSet}
              (φ : Form (Γ ×h X)%hol)
    : ⟦ (∀h φ)%hol ⟧ = λ γ, /\_{ x : [ X ]} ((⟦ φ ⟧) (γ ,, x)).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_exists_cha
              {Γ X : Ty hSet}
              (φ : Form (Γ ×h X)%hol)
    : ⟦ (∃h φ)%hol ⟧ = λ γ, \/_{ x : [ X ]} ((⟦ φ ⟧) (γ ,, x)).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_hol_eq_cha
              {Γ X : Ty hSet}
              (t₁ t₂ : Tm Γ X)
    : ⟦ (t₁ ≡ t₂)%hol ⟧ = λ γ, \/_{ _ : ⦃ t₁ ⦄ γ = ⦃ t₂ ⦄ γ } ⊤.
  Proof.
    cbn.
    use funextsec.
    intro γ.
    apply cha_lunit_min_top.
  Qed.

  Proposition interpret_hol_in_cha
              {Γ X : Ty hSet}
              (t : Tm Γ X)
              (α : Tm Γ (ℙ X)%hol)
    : ⟦ (t ∈ α)%hol ⟧ = λ γ, ⦃ α ⦄ γ (⦃ t ⦄ γ).
  Proof.
    simpl.
    apply idpath.
  Qed.

  (** * 2. Interpretation of the equality relation *)
  Proposition interpret_base_eq_cha
              (X : hSet)
    : ⟦ tripos_to_topos_eq (ty H) (BaseF X) ⟧
      =
      λ γ, \/_{ _ : pr1 γ = pr2 γ } ⊤.
  Proof.
    apply interpret_hol_eq_cha.
  Qed.
  
  Proposition interpret_unit_eq_cha
    : ⟦ tripos_to_topos_eq (ty H) 𝟙%holF ⟧ = λ _, ⊤.
  Proof.
    cbn.
    apply idpath.
  Qed.
  
  Proposition interpret_nat_eq_cha
    : ⟦ tripos_to_topos_eq (ty H) ℕ%holF ⟧ = λ γ, \/_{ _ : pr1 γ = pr2 γ } ⊤.
  Proof.
    apply interpret_hol_eq_cha.
  Qed.

  Proposition interpret_prod_eq_cha
              (X Y : TyF hSet)
    : ⟦ tripos_to_topos_eq (ty H) (X ×h Y)%holF ⟧
      =
      λ γ,
      (⟦ tripos_to_topos_eq (ty H) X ⟧) (pr11 γ ,, pr12 γ)
      ∧
      (⟦ tripos_to_topos_eq (ty H) Y ⟧) (pr21 γ ,, pr22 γ).
  Proof.
    simpl.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_pow_eq_cha
              (X : TyF hSet)
    : ⟦ tripos_to_topos_eq (ty H) (ℙ X)%holF ⟧
      =
      λ γ,
      /\_{ x : [ TyF_to_Ty (ty H) X ] } ((pr2 γ x ⇒ pr1 γ x) ∧ (pr1 γ x ⇒ pr2 γ x)).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_fun_eq_cha
              (X Y : TyF hSet)
    : ⟦ tripos_to_topos_eq (ty H) (X ⟶ Y)%holF ⟧
      =
      λ γ,
      /\_{ x : [ TyF_to_Ty (ty H) X ] }
      (/\_{ y : [ TyF_to_Ty (ty H) Y ] }
       ((pr1 γ (x ,, y) ⇒ pr2 γ (x ,, y)) ∧ (pr2 γ (x ,, y) ⇒ pr1 γ (x ,, y)))).
  Proof.
    simpl.
    apply idpath.
  Qed.

  (** * 3. Interpretation of the definedness predicate *)

  (** * 3.1. Base types *)
  Proposition interpret_base_def_cha
              (X : hSet)
    : (⟦ tripos_to_topos_def (ty H) (BaseF X) ⟧) = λ _, ⊤.
  Proof.
    cbn.
    apply idpath.
  Qed.

  (** * 3.2. Unit type *)
  Proposition interpret_unit_def_cha
    : (⟦ tripos_to_topos_def (ty H) 𝟙%holF ⟧) = λ _, ⊤.
  Proof.
    cbn.
    apply idpath.
  Qed.

  (** * 3.3. Natural numbers *)
  Proposition interpret_nat_def_cha
    : ⟦ tripos_to_topos_def (ty H) ℕ%holF ⟧ = λ _, ⊤.
  Proof.
    cbn.
    use funextsec.
    intro n.
    use cha_le_antisymm.
    - apply cha_le_top.
    - use cha_le_glb.
      cbn.
      intros α.
      use cha_to_le_exp.
      rewrite cha_lunit_min_top.
      use cha_to_le_exp.
      induction n as [ | n IHn ].
      + apply cha_min_le_l.
      + refine (cha_le_trans _ _).
        {
          use cha_eq_to_refl.
          refine (!_).
          exact (cha_min_le_eq_l IHn).
        }
        rewrite cha_min_assoc.
        refine (cha_le_trans (cha_min_le_r _ _) _).
        use cha_from_le_exp.
        use cha_glb_le.
        * exact n.
        * cbn.
          apply cha_le_refl.
  Qed.

  (** * 3.4. Products *)
  Proposition interpret_prod_def_cha
              (X Y : TyF hSet)
    : ⟦ tripos_to_topos_def (ty H) (X ×h Y)%holF ⟧
      =
      λ γ,
      (⟦ tripos_to_topos_def (ty H) X ⟧) (pr1 γ)
      ∧
      (⟦ tripos_to_topos_def (ty H) Y ⟧) (pr2 γ).
  Proof.
    simpl.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  (** * 3.5. Power sets *)
  Definition cha_subobject_power_set_def
             {X : TyF hSet}
             (α : [ TyF_to_Ty (ty H) X ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] } (α x ⇒ (⟦ tripos_to_topos_def (ty H) X ⟧) x).

  Definition cha_subobject_power_set_eq
             {X : TyF hSet}
             (α : [ TyF_to_Ty (ty H) X ] → Ω)
    : Ω
    := /\_{ x₁ : [ TyF_to_Ty (ty H) X ] }
       (/\_{ x₂ : [ TyF_to_Ty (ty H) X ] }
       ((⟦ tripos_to_topos_def (ty H) X ⟧) x₁
        ⇒ (⟦ tripos_to_topos_eq (ty H) X ⟧) (x₁ ,, x₂)
        ⇒ α x₁
        ⇒ α x₂)).

  Definition cha_subobject_power_set
             {X : TyF hSet}
             (α : [ TyF_to_Ty (ty H) X ] → Ω)
    : Ω
    := cha_subobject_power_set_def α ∧ cha_subobject_power_set_eq α.
        
  Proposition interpret_pow_def_cha
              (X : TyF hSet)
    : ⟦ tripos_to_topos_def (ty H) (ℙ X)%holF ⟧
      =
      cha_subobject_power_set.
  Proof.
    simpl.
    unfold tripos_to_topos_tm_eq.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  (** * 3.6. Function types *)
  Definition is_h_valued_morphism_cha_dom
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] }
       (/\_{ y : [ TyF_to_Ty (ty H) Y ] }
       (f (x ,, y) ⇒ ((⟦ tripos_to_topos_def (ty H) X ⟧) x))).

  Definition is_h_valued_morphism_cha_cod
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] }
       (/\_{ y : [ TyF_to_Ty (ty H) Y ] }
       (f (x ,, y) ⇒ ((⟦ tripos_to_topos_def (ty H) Y ⟧) y))).

  Definition is_h_valued_morphism_cha_eq
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := /\_{ x₁ : [ TyF_to_Ty (ty H) X ] }
       (/\_{ x₂ : [ TyF_to_Ty (ty H) X ] }
       (/\_{ y₁ : [ TyF_to_Ty (ty H) Y ] }
       (/\_{ y₂ : [ TyF_to_Ty (ty H) Y ] }
        ((⟦ tripos_to_topos_def (ty H) X ⟧) x₁
         ⇒ (⟦ tripos_to_topos_eq (ty H) X ⟧) (x₁ ,, x₂)
         ⇒ (⟦ tripos_to_topos_def (ty H) Y ⟧) y₁
         ⇒ (⟦ tripos_to_topos_eq (ty H) Y ⟧) (y₁ ,, y₂)
         ⇒ f (x₁ ,, y₁)
         ⇒ f (x₂ ,, y₂))))).

  Definition is_h_valued_morphism_cha_unique
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] }
       (/\_{ y₁ : [ TyF_to_Ty (ty H) Y ] }
       (/\_{ y₂ : [ TyF_to_Ty (ty H) Y ] }
        (f (x ,, y₁)
         ⇒ f (x ,, y₂)
         ⇒ ((⟦ tripos_to_topos_def (ty H) Y ⟧) y₁
            ∧
            (⟦ tripos_to_topos_eq (ty H) Y ⟧) (y₁ ,, y₂))))).

  Definition is_h_valued_morphism_cha_im
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] }
       ((⟦ tripos_to_topos_def (ty H) X ⟧) x ⇒ \/_{ y : [ TyF_to_Ty (ty H) Y] } (f (x ,, y))).

  Definition is_h_valued_morphism_cha
             {X Y : TyF hSet}
             (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : Ω
    := is_h_valued_morphism_cha_dom f
       ∧ is_h_valued_morphism_cha_cod f
       ∧ is_h_valued_morphism_cha_eq f
       ∧ is_h_valued_morphism_cha_unique f
       ∧ is_h_valued_morphism_cha_im f.

  Proposition interpret_dom_defined_cha
              (X Y : TyF hSet)
    : ⟦ dom_defined_function_Form (ty H) Y (tripos_to_topos_def (ty H) X) ⟧
      =
      is_h_valued_morphism_cha_dom.
  Proof.
    simpl.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_cod_defined_cha
              (X Y : TyF hSet)
    : ⟦ cod_defined_function_Form (ty H) X (tripos_to_topos_def (ty H) Y) ⟧
      =
      is_h_valued_morphism_cha_cod.
  Proof.
    simpl.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_eq_defined_cha
              (X Y : TyF hSet)
    : ⟦ eq_defined_function_Form
          (ty H)
          (tripos_to_topos_def (ty H) X)
          (tripos_to_topos_def (ty H) Y) ⟧
      =
      is_h_valued_morphism_cha_eq.
  Proof.
    simpl.
    unfold tripos_to_topos_tm_eq.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_unique_im_cha
              (X Y : TyF hSet)
    : ⟦ unique_im_function_Form (ty H) X (tripos_to_topos_def (ty H) Y) ⟧
      =
      is_h_valued_morphism_cha_unique.
  Proof.
    simpl.
    unfold tripos_to_topos_tm_eq.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_im_exists_cha
              (X Y : TyF hSet)
    : ⟦ im_exist_function_Form (ty H) Y (tripos_to_topos_def (ty H) X) ⟧
      =
      is_h_valued_morphism_cha_im.
  Proof.
    simpl.
    rewrite !interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.
  
  Proposition interpret_fun_def_cha
              (X Y : TyF hSet)
    : ⟦ tripos_to_topos_def (ty H) (X ⟶ Y)%holF ⟧
      =
      is_h_valued_morphism_cha.
  Proof.
    unfold is_h_valued_morphism_cha.
    rewrite <- interpret_dom_defined_cha.
    rewrite <- interpret_cod_defined_cha.
    rewrite <- interpret_eq_defined_cha.
    rewrite <- interpret_unique_im_cha.
    rewrite <- interpret_im_exists_cha.
    apply idpath.
  Qed.

  (** * 4. Definedness for specific types *)
  Definition eq_type_cha
             (X : TyF hSet)             
    : UU
    := (⟦ tripos_to_topos_def (ty H) X ⟧ = λ _, ⊤)
       ×
       (⟦ tripos_to_topos_eq (ty H) X ⟧ = λ x, \/_{ _ : pr1 x = pr2 x } ⊤).

  Proposition eq_type_cha_def
              {X : TyF hSet}
              (HX : eq_type_cha X)
    : ⟦ tripos_to_topos_def (ty H) X ⟧ = λ _, ⊤.
  Proof.
    exact (pr1 HX).
  Qed.

  Proposition eq_type_cha_eq
              {X : TyF hSet}
              (HX : eq_type_cha X)
    : ⟦ tripos_to_topos_eq (ty H) X ⟧ = λ x, \/_{ _ : pr1 x = pr2 x } ⊤.
  Proof.
    exact (pr2 HX).
  Qed.

  Proposition unit_eq_type
    : eq_type_cha 𝟙%holF.
  Proof.
    split.
    - exact interpret_unit_def_cha.
    - refine (interpret_unit_eq_cha @ _).
      use funextsec.
      intros (x & y).
      cbn.
      refine (!_).
      use cha_le_antisymm.
      {
        apply cha_le_top.
      }
      use cha_le_lub.
      {
        apply isapropunit.
      }
      cbn.
      apply cha_le_refl.
  Qed.

  Proposition base_eq_type
              (X : hSet)
    : eq_type_cha (BaseF X).
  Proof.
    split.
    - exact (interpret_base_def_cha X).
    - exact (interpret_base_eq_cha X).
  Qed.

  Proposition nat_eq_type
    : eq_type_cha ℕ%holF.
  Proof.
    split.
    - exact interpret_nat_def_cha.
    - exact interpret_nat_eq_cha.
  Qed.

  Proposition prod_eq_type
              {X Y : TyF hSet}
              (HX : eq_type_cha X)
              (HY : eq_type_cha Y)
    : eq_type_cha (X ×h Y)%holF.
  Proof.
    split.
    - refine (interpret_prod_def_cha _ _ @ _).
      use funextsec.
      intro γ.
      rewrite (eq_type_cha_def HX).
      rewrite (eq_type_cha_def HY).
      apply cha_lunit_min_top.
    - refine (interpret_prod_eq_cha _ _ @ _).
      use funextsec.
      intros ((x₁ & y₁) & (x₂ & y₂)).
      simpl in x₁, x₂, y₁, y₂.
      rewrite (eq_type_cha_eq HX).
      rewrite (eq_type_cha_eq HY).
      rewrite cha_frobenius.
      rewrite cha_min_comm.
      rewrite cha_frobenius.
      use cha_le_antisymm.
      + use cha_lub_le.
        cbn.
        intro p.
        induction p.
        use cha_lub_le.
        cbn.
        intro p.
        induction p.
        use cha_le_lub.
        {
          apply idpath.
        }
        cbn.
        apply cha_le_top.
      + use cha_lub_le.
        cbn.
        intro p.
        use cha_le_lub.
        {
          exact (maponpaths dirprod_pr2 p).
        }
        use cha_le_lub.
        {
          exact (maponpaths dirprod_pr1 p).
        }
        cbn.
        rewrite cha_lunit_min_top.
        apply cha_le_refl.
  Qed.

  Proposition interpret_pow_eq_type_cha
              {X : TyF hSet}
              (HX : eq_type_cha X)
    : ⟦ tripos_to_topos_def (ty H) (ℙ X)%holF ⟧ = λ _, ⊤.
  Proof.
    rewrite interpret_pow_def_cha.
    unfold cha_subobject_power_set, cha_subobject_power_set_def, cha_subobject_power_set_eq.
    rewrite (eq_type_cha_def HX).
    rewrite (eq_type_cha_eq HX).
    use funextsec.
    intro α.
    use cha_le_antisymm.
    - apply cha_le_top.
    - use cha_min_le_case.
      + use cha_le_glb.
        intro x.
        cbn.
        use cha_to_le_exp.
        apply cha_le_top.
      + use cha_le_glb.
        intro x₁.
        use cha_le_glb.
        intro x₂.
        cbn.
        do 2 use cha_to_le_exp.
        rewrite !cha_lunit_min_top.
        use cha_lub_le.
        intro p ; cbn.
        induction p.
        use cha_to_le_exp.
        rewrite cha_lunit_min_top.
        apply cha_le_refl.
  Qed.
    
  Proposition interpret_pow_omega_cha
    : ⟦ tripos_to_topos_def (ty H) (ℙ 𝟙)%holF ⟧ = λ _, ⊤.
  Proof.
    use interpret_pow_eq_type_cha.
    exact unit_eq_type.
  Qed.

  Proposition cha_subobject_power_set_nat
    : ⟦ tripos_to_topos_def (ty H) (ℙ ℕ)%holF ⟧ = λ _, ⊤.
  Proof.
    use interpret_pow_eq_type_cha.
    exact nat_eq_type.
  Qed.

  Proposition cha_subobject_power_set_nat_base
              (X : hSet)
    : ⟦ tripos_to_topos_def (ty H) (ℙ%holF (ℕ ×h BaseF X)%holF) ⟧ = λ _, ⊤.
  Proof.
    use interpret_pow_eq_type_cha.
    use prod_eq_type.
    - exact nat_eq_type.
    - exact (base_eq_type X).
  Qed.

  Proposition is_h_valued_morphism_cha_dom_eq_type
              {X Y : TyF hSet}
              (HX : eq_type_cha X)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha_dom f = ⊤.
  Proof.
    unfold is_h_valued_morphism_cha_dom.
    rewrite (eq_type_cha_def HX).
    use cha_le_antisymm.
    - apply cha_le_top.
    - use cha_le_glb.
      intro n.
      use cha_le_glb.
      intro x.
      cbn in *.
      rewrite cha_impl_top.
      apply cha_le_refl.
  Qed.

  Proposition is_h_valued_morphism_cha_cod_eq_type
              {X Y : TyF hSet}
              (HY : eq_type_cha Y)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha_cod f = ⊤.
  Proof.
    unfold is_h_valued_morphism_cha_cod.
    rewrite (eq_type_cha_def HY).
    use cha_le_antisymm.
    - apply cha_le_top.
    - use cha_le_glb.
      intro n.
      use cha_le_glb.
      intro x.
      cbn in *.
      rewrite cha_impl_top.
      apply cha_le_refl.
  Qed.

  Proposition is_h_valued_morphism_cha_eq_eq_type
              {X Y : TyF hSet}
              (HX : eq_type_cha X)
              (HY : eq_type_cha Y)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha_eq f = ⊤.
  Proof.
    unfold is_h_valued_morphism_cha_eq.
    rewrite (eq_type_cha_def HX).
    rewrite (eq_type_cha_def HY).
    rewrite (eq_type_cha_eq HX).
    rewrite (eq_type_cha_eq HY).
    use cha_le_antisymm.
    - apply cha_le_top.
    - use cha_le_glb ; intro n₁.
      use cha_le_glb ; intro n₂.
      use cha_le_glb ; intro x₁.
      use cha_le_glb ; intro x₂.
      use cha_to_le_exp.
      cbn in *.
      refine (cha_le_trans (cha_min_le_l _ _) _).
      use cha_to_le_exp.
      rewrite !cha_lunit_min_top.
      use cha_lub_le.
      intro p.
      induction p.
      do 2 use cha_to_le_exp.
      rewrite !cha_lunit_min_top.
      use cha_lub_le.
      intro p.
      induction p.
      use cha_to_le_exp.
      rewrite cha_lunit_min_top.
      apply cha_le_refl.
  Qed.
  
  Definition cha_det_rel
             {X Y : UU}
             (f : X × Y → Ω)
    : Ω
    := /\_{ x : X }
       (/\_{ y₁ : Y }
       (/\_{ y₂ : Y }
       (f (x ,, y₁) ⇒ f (x ,, y₂) ⇒ \/_{ _ : y₁ = y₂ } ⊤))).

  Proposition is_h_valued_morphism_cha_unique_det_rel
              {X Y : TyF hSet}
              (HY : eq_type_cha Y)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha_unique f = cha_det_rel f.
  Proof.
    unfold is_h_valued_morphism_cha_unique, cha_det_rel.
    rewrite (eq_type_cha_def HY).
    rewrite (eq_type_cha_eq HY).
    cbn.
    apply maponpaths.
    use funextsec ; intro n.
    apply maponpaths.
    use funextsec ; intro x₁.
    apply maponpaths.
    use funextsec ; intro x₂.
    rewrite !cha_lunit_min_top.
    apply idpath.
  Qed.

  Definition cha_total_rel
             {X Y : UU}
             (f : X × Y → Ω)
    : Ω
    := /\_{ x : X } (\/_{ y : Y } (f (x ,, y))).

  Proposition is_h_valued_morphism_cha_im_total_rel
              {X Y : TyF hSet}
              (HX : eq_type_cha X)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha_im f = cha_total_rel f.
  Proof.
    unfold is_h_valued_morphism_cha_im, cha_total_rel.
    rewrite (eq_type_cha_def HX).
    apply maponpaths.
    use funextsec ; intro n.
    apply cha_top_impl.
  Qed.
  
  Definition is_h_valued_morphism_cha_eq_type
              {X Y : TyF hSet}
              (HX : eq_type_cha X)
              (HY : eq_type_cha Y)
              (f : [ TyF_to_Ty (ty H) X ] × [ TyF_to_Ty (ty H) Y ] → Ω)
    : is_h_valued_morphism_cha f = (cha_det_rel f ∧ cha_total_rel f).
  Proof.
    unfold is_h_valued_morphism_cha.
    rewrite (is_h_valued_morphism_cha_dom_eq_type HX).
    rewrite cha_lunit_min_top.
    rewrite (is_h_valued_morphism_cha_cod_eq_type HY).
    rewrite cha_lunit_min_top.
    rewrite (is_h_valued_morphism_cha_eq_eq_type HX HY).
    rewrite cha_lunit_min_top.
    rewrite (is_h_valued_morphism_cha_unique_det_rel HY).
    rewrite (is_h_valued_morphism_cha_im_total_rel HX).
    apply idpath.
  Qed.

  Definition is_h_valued_morphism_cha_nat_base
             {X : hSet}
             (f : [ TyF_to_Ty (ty H) ℕ%holF ] × [ TyF_to_Ty (ty H) (BaseF X) ] → Ω)
    : is_h_valued_morphism_cha f = (cha_det_rel f ∧ cha_total_rel f).
  Proof.
    use is_h_valued_morphism_cha_eq_type.
    - exact nat_eq_type.
    - exact (base_eq_type X).
  Qed.

  (** * 5. Interpretation of higher-order logic with functions *)
  Proposition interpret_holF_top_cha
              (Γ : TyF hSet)
    : ⟦ tripos_to_topos_Form (ty H) (⊤ : FormF Γ)%holF ⟧ = λ _, ⊤.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_bot_cha
              (Γ : TyF hSet)
    : ⟦ tripos_to_topos_Form (ty H) (⊥ : FormF Γ)%holF ⟧ = λ _, ⊥.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_conj_cha
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
    : ⟦ tripos_to_topos_Form (ty H) (φ ∧ ψ)%holF ⟧
      =
      λ γ, (⟦ tripos_to_topos_Form (ty H) φ ⟧) γ ∧ (⟦ tripos_to_topos_Form (ty H) ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_disj_cha
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
    : ⟦ tripos_to_topos_Form (ty H) (φ ∨ ψ)%holF ⟧
      =
      λ γ, (⟦ tripos_to_topos_Form (ty H) φ ⟧) γ ∨ (⟦ tripos_to_topos_Form (ty H) ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_impl_cha
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
    : ⟦ tripos_to_topos_Form (ty H) (φ ⇒ ψ)%holF ⟧
      =
      λ γ, (⟦ tripos_to_topos_Form (ty H) φ ⟧) γ ⇒ (⟦ tripos_to_topos_Form (ty H) ψ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_neg_cha
              {Γ : TyF hSet}
              (φ : FormF Γ)
    : ⟦ tripos_to_topos_Form (ty H) (¬ φ)%holF ⟧ = λ γ, ¬ (⟦ tripos_to_topos_Form (ty H) φ ⟧) γ.
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_forall_cha
              {Γ X : TyF hSet}
              (φ : FormF (Γ ×h X)%holF)
    : ⟦ tripos_to_topos_Form (ty H) (∀h φ)%holF ⟧
      =
      λ γ,
      /\_{ x : [ TyF_to_Ty (ty H) X ]}
      ((⟦ tripos_to_topos_def (ty H) X ⟧) x ⇒ (⟦ tripos_to_topos_Form (ty H) φ ⟧) (γ ,, x)).
  Proof.
    simpl.
    rewrite interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_holF_exists_cha
              {Γ X : TyF hSet}
              (φ : FormF (Γ ×h X)%holF)
    : ⟦ tripos_to_topos_Form (ty H) (∃h φ)%holF ⟧
      =
      λ γ,
      \/_{ x : [ TyF_to_Ty (ty H) X ]}
      ((⟦ tripos_to_topos_def (ty H) X ⟧) x ∧ (⟦ tripos_to_topos_Form (ty H) φ ⟧) (γ ,, x)).
  Proof.
    simpl.
    rewrite interpret_subst_form_weak_tripos.
    apply idpath.
  Qed.

  Proposition interpret_holF_eq_cha
              {Γ X : TyF hSet}
              (t₁ t₂ : TmF Γ X)
    : ⟦ tripos_to_topos_Form (ty H) (t₁ ≡ t₂)%holF ⟧
      =
      λ γ,
      (⟦ tripos_to_topos_eq (ty H) X ⟧)
        (⦃ TmF_to_Tm (ty H) t₁ ⦄ γ
         ,,
         ⦃ TmF_to_Tm (ty H) t₂ ⦄ γ).
  Proof.
    simpl.
    rewrite interpret_subst_form_weak_tripos.
    revert t₁.
    use setquotunivprop'.
    {
      intro.
      apply isaset_hyperdoctrine_formula.
    }
    intro t₁.
    revert t₂.
    use setquotunivprop'.
    {
      intro.
      apply isaset_hyperdoctrine_formula.
    }
    intro t₂.
    apply idpath.
  Qed.

  Proposition interpret_holF_in_cha
              {Γ X : TyF hSet}
              (t : TmF Γ X)
              (α : TmF Γ (ℙ X)%holF)
    : ⟦ tripos_to_topos_Form (ty H) (t ∈ α)%holF ⟧
      =
      λ γ, ⦃ TmF_to_Tm (ty H) α ⦄ γ (⦃ TmF_to_Tm (ty H) t ⦄ γ).
  Proof.
    simpl.
    apply idpath.
  Qed.

  Proposition interpret_holF_fun_eq_cha
              {Γ X Y : TyF hSet}
              (f : TmF Γ (X ⟶ Y)%holF)
              (x : TmF Γ X)
              (y : TmF Γ Y)
    : ⟦ tripos_to_topos_Form (ty H) (FunEq f x y)%holF ⟧
      =
      λ γ, ⦃ TmF_to_Tm (ty H) f ⦄ γ (⦃ TmF_to_Tm (ty H) x ⦄ γ ,, ⦃ TmF_to_Tm (ty H) y ⦄ γ).
  Proof.
    simpl.
    revert x.
    use setquotunivprop'.
    {
      intro.
      apply isaset_hyperdoctrine_formula.
    }
    intro x.
    revert y.
    use setquotunivprop'.
    {
      intro.
      apply isaset_hyperdoctrine_formula.
    }
    intro y.
    apply idpath.
  Qed.

  (** * 6. Interpretation of standard statements *)
  Proposition interpret_lem_cha
    : (⟦ LEM_tripos H ⟧) tt = /\_{ ω : Ω } (ω ∨ ¬ ω).
  Proof.
    unfold LEM_tripos, LEM_Form, hold_Form.
    etrans.
    {
      apply (eqtohomot (interpret_holF_forall_cha _)).
    }
    etrans.
    {
      apply maponpaths.
      use funextsec.
      intro.
      rewrite (eqtohomot interpret_pow_omega_cha).
      rewrite cha_top_impl.
      apply idpath.
    }
    cbn.
    cbn.
    use cha_le_antisymm.
    - use cha_le_glb.
      intros ω.
      use cha_glb_le.
      {
        exact (λ _, ω).
      }
      cbn.
      apply cha_le_refl.
    - use cha_le_glb.
      intros ω.
      use cha_glb_le.
      {
        exact (ω tt).
      }
      cbn.
      apply cha_le_refl.
  Qed.

  Definition decidable_pred_cha
             {X : TyF hSet}
             (φ : [ TyF_to_Ty (ty H) X ] → Ω)
    : Ω
    := /\_{ x : [ TyF_to_Ty (ty H) X ] } ((⟦ tripos_to_topos_def (ty H) X ⟧) x ⇒ φ x ∨ ¬(φ x)).

  Proposition interpret_decidable_pred_cha
              (X : TyF hSet)
    : (⟦ tripos_to_topos_Form (ty H) (decidable_Form _ X) ⟧) = decidable_pred_cha.
  Proof.
    unfold decidable_Form.
    rewrite interpret_holF_forall_cha.
    rewrite interpret_holF_disj_cha.
    rewrite interpret_holF_neg_cha.
    rewrite !interpret_holF_in_cha.
    cbn.
    apply idpath.
  Qed.

  Definition decidable_pred_nat_cha
             (φ : nat → Ω)
    : Ω
    := /\_{ x : nat } (φ x ∨ ¬(φ x)).

  Proposition interpret_decidable_pred_nat_cha
    : (⟦ tripos_to_topos_Form (ty H) (decidable_Form _ ℕ%holF) ⟧) = decidable_pred_nat_cha.
  Proof.
    rewrite interpret_decidable_pred_cha.
    unfold decidable_pred_cha, decidable_pred_nat_cha.
    rewrite interpret_nat_def_cha.
    use funextsec.
    intro φ.
    apply maponpaths.
    use funextsec.
    intro n.
    apply cha_top_impl.
  Qed.

  Proposition interpret_witnessed_cha
              (X : TyF hSet)
    : (⟦ tripos_to_topos_Form (ty H) (witnessed_Form _ X) ⟧)
      =
      λ φ, \/_{ x : [ TyF_to_Ty (ty H) X ] } ((⟦ tripos_to_topos_def (ty H) X ⟧) x ∧ φ x).
  Proof.
    unfold witnessed_Form.
    rewrite interpret_holF_exists_cha.
    cbn.
    apply idpath.
  Qed.
  
  Proposition interpret_markov_cha
    : (⟦ markov_tripos H ⟧) tt
      =
      /\_{ φ : nat → Ω }
      (decidable_pred_nat_cha φ
       ⇒ ¬(¬(\/_{ n : nat } φ n))
       ⇒ \/_{ n : nat } φ n).
  Proof.
    unfold markov_tripos, markov_Form.
    etrans.
    {
      apply (eqtohomot (interpret_holF_forall_cha _)).
    }
    rewrite !interpret_holF_impl_cha.
    rewrite !interpret_holF_neg_cha.
    rewrite interpret_pow_def_cha.
    rewrite !tripos_to_topos_Form_subst.
    rewrite !interpret_subst_form_weak_tripos.
    rewrite interpret_decidable_pred_nat_cha.
    rewrite interpret_witnessed_cha.
    rewrite !interpret_nat_def_cha.
    cbn.
    apply maponpaths.
    use funextsec.
    intro φ.
    etrans.
    {
      apply maponpaths_2.
      apply (eqtohomot cha_subobject_power_set_nat).
    }
    rewrite cha_top_impl.
    apply maponpaths.
    etrans.
    {
      do 2 apply maponpaths.
      use funextsec.
      intro.
      apply cha_lunit_min_top.
    }
    apply maponpaths_2.
    do 3 apply maponpaths.
    use funextsec.
    intro.
    apply cha_lunit_min_top.
  Qed.
    
  Proposition interpret_countable_choice_cha
              (X : hSet)
    : (⟦ countable_choice_tripos H X ⟧) tt
      =
      /\_{ R : nat × X → Ω }
      (cha_total_rel R
       ⇒
       \/_{ f : nat × X → Ω }
       ((cha_det_rel f ∧ cha_total_rel f)
        ∧
        /\_{ n : nat } (/\_{ x : X } (f (n ,, x) ⇒ R (n ,, x))))).
  Proof.
    unfold countable_choice_tripos, countable_choice_Form.
    etrans.
    {
      apply (eqtohomot (interpret_holF_forall_cha _)).
    }
    rewrite cha_subobject_power_set_nat_base.
    rewrite interpret_holF_impl_cha.
    rewrite !tripos_to_topos_Form_subst.
    rewrite !interpret_subst_form_weak_tripos.
    rewrite interpret_holF_exists_cha.
    rewrite interpret_fun_def_cha.
    unfold total_rel_Form.
    rewrite interpret_holF_forall_cha.
    rewrite interpret_nat_def_cha.
    rewrite interpret_holF_exists_cha.
    rewrite interpret_base_def_cha.
    rewrite interpret_holF_in_cha.
    rewrite !tripos_to_topos_Form_subst.
    rewrite !interpret_subst_form_weak_tripos.
    unfold agrees_rel_Form.
    rewrite !interpret_holF_forall_cha.
    rewrite interpret_holF_impl_cha.
    rewrite interpret_holF_fun_eq_cha.
    rewrite interpret_holF_in_cha.
    rewrite interpret_nat_def_cha.
    rewrite interpret_base_def_cha.
    cbn.
    unfold prodtofuntoprod.
    cbn.
    apply maponpaths.
    use funextsec.
    intro R.
    rewrite cha_top_impl.
    use cha_impl_eq.
    - unfold cha_total_rel.
      apply maponpaths.
      use funextsec.
      intro n.
      rewrite cha_top_impl.
      apply maponpaths.
      use funextsec.
      intro x.
      rewrite cha_lunit_min_top.
      apply idpath.
    - apply maponpaths.
      use funextsec.
      intro f.
      rewrite is_h_valued_morphism_cha_nat_base.
      do 2 apply maponpaths.
      use funextsec.
      intro n.
      rewrite cha_top_impl.
      apply maponpaths.
      use funextsec.
      intro x.
      rewrite cha_top_impl.
      apply idpath.
  Qed.

  (** * 7. Interpretation of validity *)
  Proposition topos_of_h_valued_sets_validity
              {Γ : TyF hSet}
              (φ : FormF Γ)
              (p : ∏ (x : [ TyF_to_Ty (ty H) Γ ]),
                   ⊤ ≤ ((⟦ tripos_to_topos_def (ty H) Γ ⟧) x
                        ⇒
                        (⟦ tripos_to_topos_Form (ty H) φ ⟧) x))
    : H ⊨ φ.
  Proof.
    apply tripos_to_topos_soundness.
    exact p.
  Qed.

  Proposition topos_of_h_valued_sets_validity_closed
              (φ : FormF 𝟙%holF)
              (p : ⊤ ≤ (⟦ tripos_to_topos_Form (ty H) φ ⟧) tt)
    : H ⊨ φ.
  Proof.
    use topos_of_h_valued_sets_validity.
    intro x.
    rewrite interpret_unit_def_cha.
    cbn in x.
    induction x.
    use cha_to_le_exp.
    rewrite cha_lunit_min_top.
    exact p.
  Qed.

  Proposition topos_of_h_valued_sets_validity_complete
              {Γ : TyF hSet}
              {φ : FormF Γ}
              (p : H ⊨ φ)
              (x : [ TyF_to_Ty (ty H) Γ ])
    : ⊤ ≤ ((⟦ tripos_to_topos_def (ty H) Γ ⟧) x
           ⇒
           (⟦ tripos_to_topos_Form (ty H) φ ⟧) x).
  Proof.
    exact (tripos_to_topos_completeness H p x).
  Qed.

  Proposition topos_of_h_valued_sets_validity_complete_closed
              (φ : FormF 𝟙%holF)
              (p : H ⊨ φ)
    : ⊤ ≤ (⟦ tripos_to_topos_Form (ty H) φ ⟧) tt.
  Proof.
    refine (cha_le_trans (topos_of_h_valued_sets_validity_complete p tt) _).
    rewrite interpret_unit_def_cha.
    rewrite cha_top_impl.
    apply cha_le_refl.
  Qed.

  Proposition topos_of_h_valued_sets_validity_equiv
              (φ : FormF 𝟙%holF)
    : (H ⊨ φ) ≃ (⊤ ≤ (⟦ tripos_to_topos_Form (ty H) φ ⟧) tt).
  Proof.
    use weqimplimpl.
    - exact (topos_of_h_valued_sets_validity_complete_closed φ).
    - exact (topos_of_h_valued_sets_validity_closed φ).
    - apply isaprop_validity_tripos_to_topos.
    - apply propproperty.
  Qed.
      
  (** * 8. LEM and Boolean algebras *)
  Proposition topos_of_h_valued_sets_boolean_to_LEM
              (HΩ : is_boolean_algebra Ω)
    : H ⊨ LEM_Form hSet.
  Proof.
    use topos_of_h_valued_sets_validity_closed.
    refine (cha_le_trans _ (cha_eq_to_refl (!interpret_lem_cha))).
    use cha_le_glb.
    intro ω.
    pose (HΩ ω) as p.
    cbn ; cbn in p.
    rewrite p.
    apply cha_le_refl.
  Qed.

  Proposition topos_of_h_valued_sets_LEM_to_boolean
              (p : H ⊨ LEM_Form hSet)
    : is_boolean_algebra Ω.
  Proof.
    intro ω.
    use cha_le_antisymm.
    {
      apply cha_le_top.
    }
    refine (cha_le_trans (topos_of_h_valued_sets_validity_complete_closed _ p) _).
    refine (cha_le_trans (cha_eq_to_refl (interpret_lem_cha)) _).
    use cha_glb_le.
    {
      exact ω.
    }
    cbn.
    apply cha_le_refl.
  Qed.

  (** * 9. Forcing relation *)
  Context (B : cha_basis Ω).

  Definition forces_h_valued_sets
             (b : B)
             {Γ : TyF hSet}
             (φ : FormF Γ)
             (γ : [ TyF_to_Ty (ty H) Γ ])
    : hProp
    := cha_basis_incl b ≤ (⟦ tripos_to_topos_Form (ty H) φ ⟧) γ.

  Local Notation "b ⊩_{ γ } φ" := (forces_h_valued_sets b φ γ) (at level 100).

  Proposition validity_forces_h_valued_set
              {φ : FormF 𝟙%holF}
              (p : ∏ (b : B), b ⊩_{ tt } φ)
    : H ⊨ φ.
  Proof.
    use (topos_of_h_valued_sets_validity_closed φ).
    rewrite (cha_basis_eq B ⊤).
    use cha_lub_le.
    intros (b & q).
    apply p.
  Qed.

  Proposition forces_h_valued_sets_top
              (b : B)
              {Γ : TyF hSet}
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : b ⊩_{ γ } ⊤%holF.
  Proof.
    unfold forces_h_valued_sets.
    cbn.
    apply cha_le_top.
  Qed.

  Proposition forces_h_valued_sets_bot
              (b : B)
              {Γ : TyF hSet}
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } ⊥%holF) ≃ cha_basis_incl b ≤ ⊥.
  Proof.
    unfold forces_h_valued_sets.
    cbn.
    exact (idweq _).
  Qed.    

  Proposition forces_h_valued_sets_conj
              (b : B)
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } (φ ∧ ψ)%holF)
      ≃
      hconj (b ⊩_{ γ } φ) (b ⊩_{ γ } ψ).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_conj_cha.
    apply cha_le_conj.
  Qed.

  Proposition forces_h_valued_sets_disj
              (b : B)
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } (φ ∨ ψ)%holF)
      ≃
      ∃ (W : UU)
        (f : W → B),
      downwards_closed B f
      ×
      (cha_basis_incl b ≤ \/_{ w : W } cha_basis_incl (f w))
      ×
      (∏ (w : W), (f w ⊩_{ γ } φ) ⨿ (f w ⊩_{ γ } ψ)).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_disj_cha.
    unfold covering_property_basis.
    apply cha_le_disj.
  Qed.
    
  Proposition forces_h_valued_sets_impl
              (b : B)
              {Γ : TyF hSet}
              (φ ψ : FormF Γ)
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } (φ ⇒ ψ)%holF)
      ≃
      ∏ (b' : B),
      cha_basis_incl b' ≤ cha_basis_incl b
      → (b' ⊩_{ γ } φ)
      → (b' ⊩_{ γ } ψ).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_impl_cha.
    apply (cha_le_exp_basis B).
  Qed.

  Proposition forces_h_valued_sets_forall
              (b : B)
              {Γ X : TyF hSet}
              (φ : FormF (Γ ×h X)%holF)
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } (∀h φ)%holF)
      ≃
      ∏ (x : [ TyF_to_Ty (ty H) X ])
        (b' : B),
      cha_basis_incl b' ≤ cha_basis_incl b
      → cha_basis_incl b' ≤ (⟦ tripos_to_topos_def (ty H) X ⟧) x
      → b' ⊩_{ γ ,, x } φ.
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_forall_cha.
    refine (_ ∘ cha_le_glb_weq _ _)%weq.
    use weqonsecfibers.
    intro x.
    simpl.
    exact (cha_le_exp_basis B _ _ _).
  Qed.

  Proposition forces_h_valued_sets_exists
              (b : B)
              {Γ X : TyF hSet}
              (φ : FormF (Γ ×h X)%holF)
              (γ : [ TyF_to_Ty (ty H) Γ ])
    : (b ⊩_{ γ } (∃h φ)%holF)
      ≃
      ∃ (W : UU)
        (f : W → B),
      downwards_closed B f
      ×
      (cha_basis_incl b ≤ \/_{ w} cha_basis_incl (f w))
      ×
      (∏ (w : W),
       ∑ (x : [ TyF_to_Ty (ty H) X ]),
       (cha_basis_incl (f w) ≤ (⟦ tripos_to_topos_def (ty H) X ⟧) x)
       ×
       (f w ⊩_{ γ ,, x } φ)).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_exists_cha.
    refine (_ ∘ cha_le_lub_basis B _ _)%weq.
    unfold covering_property_basis.
    use logeqweq.
    - use factor_through_squash_hProp.
      intros ( W & f & Hf₁ & Hf₂ & Hf₃ ).
      use hinhpr.
      refine (W ,, f ,, Hf₁ ,, Hf₂ ,, _).
      intros w.
      specialize (Hf₃ w).
      refine (pr1 Hf₃ ,, _).
      apply cha_le_conj.
      exact (pr2 Hf₃).
    - use factor_through_squash_hProp.
      intros ( W & f & Hf₁ & Hf₂ & Hf₃ ).
      use hinhpr.
      refine (W ,, f ,, Hf₁ ,, Hf₂ ,, _).
      intros w.
      specialize (Hf₃ w).
      refine (pr1 Hf₃ ,, _).
      apply cha_le_conj.
      exact (pr2 Hf₃).
  Qed.

  Proposition forces_h_valued_sets_eq
              (b : B)
              {Γ X : TyF hSet}
              (γ : [ TyF_to_Ty (ty H) Γ ])
              (t₁ t₂ : TmF Γ X)
    : (b ⊩_{ γ } (t₁ ≡ t₂)%holF)
      ≃
      (cha_basis_incl b
       ≤
       (⟦ tripos_to_topos_eq (ty H) X ⟧)
         (⦃ TmF_to_Tm (ty H) t₁ ⦄ γ
          ,,
          ⦃ TmF_to_Tm (ty H) t₂ ⦄ γ)).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_eq_cha.
    exact (idweq _).
  Qed.

  Proposition forces_h_valued_sets_in
              (b : B)
              {Γ X : TyF hSet}
              (γ : [ TyF_to_Ty (ty H) Γ ])
              (t : TmF Γ X)
              (α : TmF Γ (ℙ X)%holF)
    : (b ⊩_{ γ } (t ∈ α)%holF)
      ≃
      (cha_basis_incl b ≤ ⦃ TmF_to_Tm (ty H) α ⦄ γ (⦃ TmF_to_Tm (ty H) t ⦄ γ)).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_in_cha.
    exact (idweq _).
  Qed.

  Proposition forces_h_valued_sets_fun_eq
              (b : B)
              {Γ X Y : TyF hSet}
              (γ : [ TyF_to_Ty (ty H) Γ ])
              (f : TmF Γ (X ⟶ Y)%holF)
              (x : TmF Γ X)
              (y : TmF Γ Y)
    : (b ⊩_{ γ } (FunEq f x y))
      ≃
      (cha_basis_incl b
       ≤
       ⦃ TmF_to_Tm (ty H) f ⦄ γ (⦃ TmF_to_Tm (ty H) x ⦄ γ ,, ⦃ TmF_to_Tm (ty H) y ⦄ γ)).
  Proof.
    unfold forces_h_valued_sets.
    rewrite interpret_holF_fun_eq_cha.
    exact (idweq _).
  Qed.
End HOLCompleteHeyting.

Definition interpret_ty_cha
           (Ω : complete_heyting_algebra)
           (X : Ty hSet)
  : hSet
  := interpret_ty_weak_tripos (h_valued_sets_weak_tripos_with_nats Ω) (λ z, z) X.

Notation "[ X ]_{ Ω }" := (interpret_ty_cha Ω X) : heyting.

Definition interpret_tm_cha
           (Ω : complete_heyting_algebra)
           {Γ X : Ty hSet}
           (t : Tm Γ X)
  : [ Γ ]_{ Ω } → [ X ]_{ Ω }
  := interpret_tm_weak_tripos (h_valued_sets_weak_tripos_with_nats Ω) (λ z, z) t.

Notation "⦃ t ⦄_{ Ω }" := (interpret_tm_cha Ω t) : heyting.

Definition interpret_form_cha
           (Ω : complete_heyting_algebra)
           {Γ : Ty hSet}
           (φ : Form Γ)
  : [ Γ ]_{ Ω } → Ω
  := interpret_form_weak_tripos (h_valued_sets_weak_tripos_with_nats Ω) (λ z, z) φ.

Notation "⟦ φ ⟧_{ Ω }" := (interpret_form_cha Ω φ) : heyting.

Notation "b ⊩_{ γ } φ" := (forces_h_valued_sets b φ γ) (at level 100) : heyting.
