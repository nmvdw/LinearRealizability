(**

 This file contains various standard axioms in higher-order logic. Their translated versions
 to the language of triposes is also included. The statement of interests are
 - Law of excluded middle
 - Markov's principle

 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.

Require Import HigherOrderLogic.HOL.
Require Import HigherOrderLogic.HOLFunctions.
Require Import HigherOrderLogic.TriposToTopos.Translation.

Section Statements.
  Context (B : UU).

  Local Open Scope holF.

  Definition hold_Form : FormF (ℙ 𝟙 : TyF B)
    := !! ∈ var _.
  
  Definition LEM_Form : FormF (𝟙 : TyF B)
    := (∀h (hold_Form [ π₂ (var _) ] ∨ ¬(hold_Form [ π₂ (var _) ]))).
  
  Definition decidable_Form (A : TyF B) : FormF (ℙ A)
    := let φ := π₁ (var (ℙ A ×h A)) in
       let x := π₂ (var (ℙ A ×h A)) in
       (∀h (x ∈ φ ∨ ¬(x ∈ φ))).

  Definition witnessed_Form (A : TyF B) : FormF (ℙ A)
    := let φ := π₁ (var (ℙ A ×h A)) in
       let x := π₂ (var (ℙ A ×h A)) in
       (∃h (x ∈ φ)).
  
  Definition markov_Form : FormF (𝟙 : TyF B)
    := let φ := π₂ (var (𝟙 ×h ℙ ℕ)) in
       (∀h ((decidable_Form ℕ) [ φ ]
            ⇒ ¬(¬(witnessed_Form ℕ) [ φ ])
            ⇒ (witnessed_Form ℕ) [ φ ])).
End Statements.

#[global] Opaque is_inductive_Form is_subobject_power_set_Form is_function_Form.

Section Translations.
  Context (H : weak_tripos_with_nats).

  Let B : UU := (ty H)%hd.

  Local Open Scope hol.

  Definition LEM_tripos : Form (𝟙 : Ty B)
    := tripos_to_topos_Form _ (LEM_Form B).
  
  Definition markov_tripos : Form (𝟙 : Ty B)
    := tripos_to_topos_Form _ (markov_Form B).
End Translations.
