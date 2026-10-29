(**

 The realizability tripos


 *)
Require Import UniMath.MoreFoundations.All.
Require Import UniMath.CategoryTheory.Core.Prelude.
Require Import UniMath.CategoryTheory.Categories.HSET.All.
Require Import UniMath.CategoryTheory.Arithmetic.NNO.
Require Import UniMath.CategoryTheory.ElementaryTopos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Hyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.FirstOrderHyperdoctrine.
Require Import UniMath.CategoryTheory.Hyperdoctrines.HyperdoctrineNat.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Tripos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.TriposToTopos.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Construction.
Require Import UniMath.CategoryTheory.Hyperdoctrines.Completion.Naturals.
Require Import UniMath.CategoryTheory.Hyperdoctrines.PartialEqRels.InternalLogic.

Require Import Basics.CombinatoryAlgebra.
Require Import Basics.Completeness.
Require Import Basics.Combinators.
Require Import RealizabilityTopos.RealizabilityTripos.

Local Open Scope ca.
Local Open Scope cat.

Section RealizabilityTopos.
  Context (A : combinatory_algebra).

  Definition realizability_weak_tripos
    : weak_tripos
    := tripos_completion (realizability_preorder_tripos A).

  Definition realizability_weak_tripos_with_nats
    : weak_tripos_with_nats
    := preorder_tripos_with_nats_completion
         (realizability_preorder_tripos_with_nats A).
  
  Definition realizability_topos
    : Topos
    := weak_tripos_to_topos realizability_weak_tripos.

  Definition realizability_topos_NNO
    : NNO (Topos_Terminal realizability_topos)
    := preorder_tripos_to_topos_NNO
         (realizability_preorder_tripos A)
         (realizability_preorder_tripos_nats A).

  Definition realizability_topos_internal_logic
    : weak_tripos_with_nats
    := per_subobject_weak_tripos_with_nats realizability_weak_tripos_with_nats.
End RealizabilityTopos.
