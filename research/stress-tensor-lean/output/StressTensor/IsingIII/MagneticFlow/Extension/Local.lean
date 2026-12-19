module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Word
public import StressTensor.IsingIII.StarCore.Magnetic.Basic
public import StressTensor.IsingIII.FieldIdentity.Polynomial
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-! # Lifting equalities on magnetic words to the joint invariant domain -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress Label stressLabel)
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (Paired)
open scoped SchwartzMap

section Paired
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {A B A' B' : Module.End ℂ D}

/-- Agreement on a total family passes first to both formal adjoints
on every input, then back to the given operators on their whole domain. -/
theorem eq_of_total_pairs {ι : Type*} (u : ι → D)
    (ht : ∀ z : H, (∀ i, ⟪z, (u i).val⟫_ℂ = 0) → z = 0)
    (ha : Paired A A') (hb : Paired B B') (he : ∀ i, A (u i) = B (u i)) : A = B := by
  have had (x : D) : A' x = B' x := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine ht _ fun i => ?_
    rw [inner_sub_left, ← ha, ← hb, he, sub_self]
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine ht _ fun i => ?_
  rw [inner_sub_left, ← ha.symm, ← hb.symm, had, sub_self]

theorem paired_zero : Paired (0 : Module.End ℂ D) 0 := by
  intro x y
  simp

theorem paired_sum {ι : Type*} [Fintype ι] {P Q : ι → Module.End ℂ D}
    (hp : ∀ i, Paired (P i) (Q i)) : Paired (∑ i, P i) (∑ i, Q i) := by
  intro x y
  simp only [LinearMap.sum_apply, Submodule.coe_sum, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ => hp i x y

end Paired

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {O : Set (Point 2)}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {A B A' B' : Module.End ℂ Y.domain}

theorem eq_of_local_words (h : IsMagneticCFTLimit ν z μ R Δ) (hm : Magnetic Y σ)
    (ho : IsOpen O) (hn : O.Nonempty) (ha : Paired A A') (hb : Paired B B')
    (he : ∀ v, LocalWord O v → A (Y.word (magneticWord σ v) Y.vacuum) =
      B (Y.word (magneticWord σ v) Y.vacuum)) : A = B := by
  refine eq_of_total_pairs (fun v : {v // LocalWord O v} =>
    Y.word (magneticWord σ v.val) Y.vacuum) ?_ ha hb (fun v => he v.val v.property)
  intro x hx
  apply (Wick.actualPair h.2.1.reconstruction).zero_of_local_orthogonal ho hn
  intro v hv
  rw [← hm.2 v]
  exact hx ⟨v,hv⟩

theorem zero_of_local_words (h : IsMagneticCFTLimit ν z μ R Δ) (hm : Magnetic Y σ)
    (ho : IsOpen O) (hn : O.Nonempty) (ha : Paired A A')
    (he : ∀ v, LocalWord O v → A (Y.word (magneticWord σ v) Y.vacuum) = 0) :
    A = 0 :=
  eq_of_local_words h hm ho hn ha paired_zero he

/-- Right-to-left insertion transports annihilation of the vacuum to
each word whose letters commute with the given operator. -/
theorem zero_on_word (A : Module.End ℂ Y.domain) (hv : A Y.vacuum = 0)
    (hc : ∀ f : RealTest, Edge.Supported O f →
      Commute A (Y.act σ (JointField.complexify f))) {v : List RealTest} (hl : LocalWord O v) :
    A (Y.word (magneticWord σ v) Y.vacuum) = 0 := by
  induction v with
  | nil => exact hv
  | cons f v ih =>
    let T := Y.act σ (JointField.complexify f)
    let x := Y.word (magneticWord σ v) Y.vacuum
    have he : A (T x) = T (A x) := DFunLike.congr_fun (hc f (hl f List.mem_cons_self)).eq x
    have hx : A x = 0 := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    simp only [magneticWord, JointField.word, List.map_cons, List.prod_cons]
    change A (T x) = 0
    rw [he, hx, map_zero]

theorem zero_of_vacuum (h : IsMagneticCFTLimit ν z μ R Δ) (hm : Magnetic Y σ)
    (ho : IsOpen O) (hn : O.Nonempty) (ha : Paired A A') (hv : A Y.vacuum = 0)
    (hc : ∀ f : RealTest, Edge.Supported O f →
      Commute A (Y.act σ (JointField.complexify f))) : A = 0 :=
  zero_of_local_words h hm ho hn ha fun _ hl => zero_on_word A hv hc hl

end StressTensor.IsingIII.MagneticFlow
