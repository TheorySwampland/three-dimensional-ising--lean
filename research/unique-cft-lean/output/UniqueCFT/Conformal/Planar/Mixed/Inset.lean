module

public import UniqueCFT.Lattice.Planar.Mixed.Contract
public import UniqueCFT.Conformal.Planar.Mixed.Jump
public import UniqueCFT.Lattice.Planar.Mixed.Scale
import Mathlib.Analysis.Real.Cardinality

/-! Mixed duality for every partition admitting an inward homothety.
A whole interval of rescaled copies lies in one unitary orbit. Since
the strict buffer makes the exceptional cuts countable, one of those
copies has duality, which transports back to the original partition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Coupling Set MixedInset
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {Δ : ℝ} {U V W : Set ℂ} {c : ℂ} {r : ℝ}

theorem PlanePartition.shrink (h : PlanePartition U W V) (c : ℂ) (hr : 0 < r) :
    PlanePartition (shrink c r ⁻¹' U) (shrink c r ⁻¹' W) (shrink c r ⁻¹' V) := by
  obtain ⟨_,hk⟩ := MixedInset.lipschitz c hr
  exact h.pull (f := homeo c hr) hk

theorem Records.mixed_inset (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (h : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : MixedInset U V c) :
    (D.mixed V W).commutant = D.mixed U W := by
  obtain ⟨l,hl,hl₁,hf⟩ := hi.family
  have hneg {s : ℝ} (hs : s ∈ Icc (-1) (-l)) : -s ∈ Icc l 1 :=
    ⟨le_neg.mpr hs.2,neg_le.mpr hs.1⟩
  let F (A : Set ℂ) (s : ℝ) := shrink c (-s) ⁻¹' A
  have hp : ∀ s ∈ Icc (-1) (-l), PlanePartition (F U s) (F W s) (F V s) :=
    fun _ h' => h.shrink c (hl.trans_le (hneg h').1)
  have hl' : -1 < -l := neg_lt_neg hl₁
  have hc := D.countable_mixed_exception hμ hl' hp (by
    intro s hs t ht hst
    refine ⟨?_,hf _ (hneg hs) _ (hneg ht) (neg_lt_neg hst)⟩
    rcases hb with hb|hb
    · exact .inl (preimage_bounded hb c (hl.trans_le (hneg hs).1))
    · exact .inr (preimage_bounded hb c (hl.trans_le (hneg ht).1)))
  by_contra hne
  apply hl'.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply hc.mono
  intro s hs'
  have he := D.mixedAction_shrink hμ hs c (hl.trans_le (hneg (Ioo_subset_Icc_self hs')).1)
  exact ⟨hs',fun he' => hne (he.exact (U := U) (W := W) (V := V) he')⟩

end UniqueCFT.Entropy.Planar
end
