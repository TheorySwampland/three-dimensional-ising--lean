module

public import UniqueCFT.Model.Loop.MixedPatch
public import UniqueCFT.Model.Loop.MixedJump
import Mathlib.Analysis.Real.Cardinality

/-! A finite series of local additions suffices to recover the
original mixed duality. The enlarged endpoint can be chosen from a
buffered one-parameter family. Its number of patches may depend on
the chosen parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V U' V' : Set ℂ}

/-- A geometric patch series with its local costs and left/right retractions. -/
def PatchSeries (U W V U' V' : Set ℂ) : Prop :=
  ∃ (n : ℕ) (L J : ℕ → Set ℂ), L 0 = U ∧ J 0 = V ∧ L n = U' ∧ J n = V' ∧
    (∀ i ≤ n, PlanePartition (L i) W (J i)) ∧
    ∀ i < n, L i ⊆ L (i+1) ∧ J (i+1) ⊆ J i ∧
      LocalPatch hμ hR (L i) W (J i ∩ L (i+1))

theorem mixed_patch_steps {n : ℕ} {L J : ℕ → Set ℂ}
    (hp : ∀ i ≤ n, PlanePartition (L i) W (J i))
    (hs : ∀ i < n, L i ⊆ L (i+1) ∧ J (i+1) ⊆ J i ∧
      LocalPatch hμ hR (L i) W (J i ∩ L (i+1)))
    (he : mixed hμ hR (L n) W = (mixed hμ hR (J n) W).commutant) :
    mixed hμ hR (L 0) W = (mixed hμ hR (J 0) W).commutant := by
  induction n with
  | zero => exact he
  | succ n ih =>
    obtain ⟨hu,hv,hc⟩ := hs n (Nat.lt_succ_self _)
    exact ih (fun i hi => hp i (Nat.le_succ_of_le hi))
      (fun i hi => hs i (Nat.lt_succ_of_lt hi))
      (mixed_patch hμ hR (hp n (Nat.le_succ _)) (hp _ le_rfl) hu hv hc he)

theorem mixed_patch_series (hp : PatchSeries hμ hR U W V U' V')
    (he : mixed hμ hR U' W = (mixed hμ hR V' W).commutant) :
    mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  obtain ⟨n,L,J,rfl,rfl,rfl,rfl,hp,hs⟩ := hp
  exact mixed_patch_steps hμ hR hp hs he

theorem mixed_patch_buffer {L J : ℝ → Set ℂ} {l r : ℝ} (hlr : l < r)
    (hp : ∀ t ∈ Icc l r, PlanePartition (L t) W (J t))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      (Bornology.IsBounded (L s) ∨ Bornology.IsBounded (J t)) ∧
      L s ⊆ L t ∧ J t ⊆ J s ∧ Disjoint (closure (L s)) (closure (J t)))
    (hs : ∀ t ∈ Ioo l r, PatchSeries hμ hR U W V (L t) (J t)) :
    mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  have hc := countable_mixed_exception hμ hR (W := fun _ => W) hlr hp hm
  by_contra hn
  apply hlr.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply hc.mono
  exact fun t ht => ⟨ht,fun he => hn (mixed_patch_series hμ hR (hs t ht) he.symm)⟩

end UniqueCFT.GNS
end
