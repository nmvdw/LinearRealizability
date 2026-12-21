(**

 This file contains various standard axioms in higher-order logic. Their translated versions
 to the language of triposes is also included. The statement of interests are
 - Law of excluded middle
 - Markov's principle
 - Axiom of countable choice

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

  Definition total_rel_Form {b : B} : FormF (ℙ (ℕ ×h BaseF b))
    := let φ := π₁ (π₁ (var ((ℙ (ℕ ×h BaseF b) ×h ℕ) ×h BaseF b))) in
       let n := π₂ (π₁ (var ((ℙ (ℕ ×h BaseF b) ×h ℕ) ×h BaseF b))) in
       let y := π₂ (var ((ℙ (ℕ ×h BaseF b) ×h ℕ) ×h BaseF b)) in
       (∀h (∃h (⟨ n , y ⟩ ∈ φ))).

  Definition agrees_rel_Form (b : B) : FormF (ℙ (ℕ ×h BaseF b) ×h (ℕ ⟶ BaseF b))
    := let Γ := ((ℙ (ℕ ×h BaseF b) ×h (ℕ ⟶ BaseF b)) ×h ℕ) ×h BaseF b in
       let φ := π₁ (π₁ (π₁ (var Γ))) in
       let f := π₂ (π₁ (π₁ (var Γ))) in
       let n := π₂ (π₁ (var Γ)) in
       let y := π₂ (var Γ) in
       (∀h (∀h (FunEq f n y ⇒ ⟨ n , y ⟩ ∈ φ))).
  
  Definition countable_choice_Form (b : B) : FormF (𝟙 : TyF B)
    := (∀h (total_rel_Form [ π₂ (var _) ]
            ⇒
            ∃h ((agrees_rel_Form b) [ ⟨ π₂ (π₁ (var _)) , π₂ (var _) ⟩ ]))).
End Statements.

Section Translations.
  Context (H : weak_tripos_with_nats).

  Let B : UU := (ty H)%hd.

  Local Open Scope hol.

  Definition LEM_tripos : Form (𝟙 : Ty B)
    := tripos_to_topos_Form _ (LEM_Form B).
  
  Definition markov_tripos : Form (𝟙 : Ty B)
    := tripos_to_topos_Form _ (markov_Form B).

  Definition countable_choice_tripos (b : B) : Form (𝟙 : Ty B)
    := tripos_to_topos_Form _ (countable_choice_Form B b).
End Translations.
