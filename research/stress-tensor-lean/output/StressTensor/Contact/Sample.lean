module

public import StressTensor.Contact.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform bounds for an arbitrary test in one shell, its constant
part and its first-order remainder. Magnetic products use coefficients
with independently chosen lower cutoffs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Agreement (FiniteSpin)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n k t s l : ℕ}
    {R M a Z : ℝ} {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ}

/-- Independent lower radii, all lying in the indicated interval. -/
def Between (w : Fin m → Site → ℝ) (n s t : ℕ) (G : Fin m → Observable) : Prop :=
  ∀ i, ∃ u : ℕ, s ≤ u ∧ u ≤ t ∧ G i = leg (w i) u n

theorem between_two {G : Fin m → Observable} (hst : s ≤ t)
    (hg : ∀ j, G j = leg (w j) s n ∨ G j = leg (w j) t n) : Between w n s t G := by
  intro i
  rcases hg i with e|e
  · exact ⟨s,le_rfl,hst,e⟩
  exact ⟨t,hst,le_rfl,e⟩

theorem Between.extend {G J : Fin m → Observable} (h : Between w n s t G) (htl : t ≤ l)
    (hJ : ∀ j, J j = G j ∨ J j = leg (w j) l n) : Between w n s l J := by
  intro i
  obtain ⟨u,hu,hu',e⟩ := h i
  rcases hJ i with e'|e'
  · exact ⟨u,hu,hu'.trans htl,e'.trans e⟩
  exact ⟨l,hu.trans (hu'.trans htl),le_rfl,e'⟩

theorem Between.locality {G : Fin m → Observable} (h : Between w n s t G) (i : Fin m) :
    SpinLocal (band s n) (G i) := by
  obtain ⟨u,hu,_,e⟩ := h i
  rw [e]
  exact (leg_local _ _ _).mono (band_mono hu le_rfl)

theorem Between.product_local {G : Fin m → Observable} (h : Between w n s t G)
    (I : Finset (Fin m)) : SpinLocal (band s n) (fun σ => ∏ i ∈ I, G i σ) :=
  local_product fun i _ => h.locality i

namespace Sample

variable (h : Sample c a Z n w A)
include h

theorem positive : 0 < n := by
  by_contra! he
  have := h.lower
  norm_num [Nat.eq_zero_of_le_zero he] at this

theorem bounded (i : Fin m) (s t r : ℕ) (ht : t ≤ r) (hr : 0 < r)
    (hk : 0 < k) (hk' : k ≤ 4*(m+1)) :
    Level ν (leg (w i) s t) k (c.weight * amplitude ν a Z r) := by
  have ha := h.packet.mesh
  have hz := h.packet.unit
  have hm := zero_lt_one.trans_le c.constant
  have hs : band s t ⊆ box r := (band_mono le_rfl ht).trans (band_subset s r)
  have he := c.field k hk hk' r hr (band s t) hs (Z * a^3 * M) (by positivity)
    (w i) (fun x _ => h.packet.bound i x)
  exact he.mono (le_of_eq (by unfold Control.weight amplitude; ring))

theorem frozen_bound (i : Fin m) (s : ℕ) (ht : 0 < t) (hk : 0 < k) (hk' : k ≤ 4) :
    Level ν (frozen (w i) s t) k (c.weight * amplitude ν a Z t) := by
  have ha := h.packet.mesh
  have hz := h.packet.unit
  have hm := zero_lt_one.trans_le c.constant
  have he := c.field k hk (by omega) t ht (band s t) (band_subset s t) (Z * a^3 * M)
    (by positivity) (fun _ => w i 0) (fun _ _ => h.packet.bound i 0)
  exact he.mono (le_of_eq (by unfold Control.weight amplitude; ring))

theorem error_bound (i : Fin m) (s : ℕ) (ht : 0 < t) :
    Level ν (error (w i) s t) 2 (c.weight * amplitude ν a Z t * (a*t)) := by
  have ha := h.packet.mesh
  have hz := h.packet.unit
  have hm := zero_lt_one.trans_le c.constant
  have he := c.field 2 (by decide) (by omega) t ht (band s t) (band_subset s t)
    (Z * a^3 * M * (a*t)) (by positivity) (fun x => w i x - w i 0)
    (fun x hx => (h.packet.diff i x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_band.mp hx).2.le) ha.le) (by positivity)))
  exact he.mono (le_of_eq (by unfold Control.weight amplitude; ring))

theorem diff_bound (i : Fin m) (hst : s ≤ t) (ht : 0 < t)
    (hk : 0 < k) (hk' : k ≤ 4) :
    Level ν (fun σ => leg (w i) s n σ - leg (w i) t n σ) k
      (c.weight * amplitude ν a Z t) := by
  simp only [leg_diff _ hst]
  exact h.bounded i _ _ _ (min_le_left ..) ht hk (by omega)

theorem product_bound {G : Fin m → Observable} (hg : Between w n s t G)
    (I : Finset (Fin m)) (hk : 0 < k) (hk' : k ≤ 4) :
    Level ν (fun σ => ∏ i ∈ I, G i σ) k (c.product k) := by
  apply subproduct I hk
  intro i
  obtain ⟨r,_,_,e⟩ := hg i
  rw [e]
  have he := h.bounded i r n n le_rfl h.positive (Nat.mul_pos hk (Nat.succ_pos m))
    (Nat.mul_le_mul_right _ hk')
  exact he.mono (mul_le_mul_of_nonneg_left (h.growth.amplitude_le h.positive h.upper)
    c.weight_pos.le)

end Sample
end StressTensor.Contact
end
