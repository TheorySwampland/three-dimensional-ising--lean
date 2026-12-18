module

public import StressTensor.Contact.CoarsePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For an arbitrary magnetic packet compare the chosen lattice
polarization with the affine cell, both at zero cutoff and with the
full support of the cell excised. The common intermediate cutoff is
chosen once for an accuracy, before taking either limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Channel)
open StressTensor.Agreement (ceil_radius_le)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {o : Origin ν}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ}
    {ω δ τ θ L M ε : ℝ} {N : ℕ} {j : Channel}

/-- The constants in this predicate are independent of the finite
box and the magnetic packet. -/
def AtSlot (ν : CriticalState) (z : ℝ → NormalizationFactor) (m : ℕ) (L M ε a : ℝ)
    (t : ℕ) (F G : Observable) : Prop :=
  ∀ n : ℕ, 1 ≤ a*(n:ℝ) → a*(n:ℝ) ≤ L →
    ∀ w : Fin m → Site → ℝ, Packet w a (z a : ℝ) M →
      |readingCut ν F w n t - readingCut ν G w n 0| ≤ ε*a^3

private theorem four_changes {x y z w u C : ℝ}
    (h₁ : |x-y| ≤ C) (h₂ : |y-z| ≤ C) (h₃ : |z-w| ≤ C) (h₄ : |u-w| ≤ C) :
    |x-u| ≤ 4*C := by
  have h₅ := abs_sub_le x y z
  have h₆ := abs_sub_le x z w
  have h₇ := abs_sub_le x w u
  rw [abs_sub_comm u w] at h₄
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem coarse_slot (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (g : CoarseMargin o ω δ τ θ N) (hm : Affine.MassBound ν j.polarization)
    (hx : CoarseEstimate ν ℓ ω δ τ N j)
    (m : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℕ,
      (t = 0 ∨ t = ⌈4 * coarseCutoff ω y * y / a⌉₊) →
      AtSlot ν z m L M ε a t ((coarse ν ω y j.polarization).value a⁻¹)
        (source ℓ j.polarization) := by
  obtain ⟨c⟩ := control hb m hL hM
  obtain ⟨B,hB,hc⟩ := coarse_controlled g hb hm hx
  have he : 0 < ε/4 := by positivity
  have he' : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ ∧ ρ ≤ 1/2 :=
    (show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and
      (mesh_zero.eventually_le_const (half_pos zero_lt_one))
  obtain ⟨ρ,⟨hρ,hρ'⟩,h₁,h₂⟩ := (he'.and
    ((cutoff_cost (C := o.latticeCost c) o.exponent_pos he).and
      (cutoff_cost (C := o.coarseCost c θ B) (sub_pos.mpr g.gain) he))).exists
  have hhalf := half_pos hρ
  have hs := (Unit.Ratio.mesh_channel g.width g.mirror g.rate g.tail g.separation
    (ν := ν) (ℓ := ℓ) (j := j) hx hhalf).mul_const ((o.attach c).product 1)
  rw [zero_mul] at hs
  have hs' := eventually_curry_iff.mp (hs.eventually_le_const he)
  filter_upwards [self_mem_nhdsWithin,hc,hs',
    (coarse_radius_small g.width_lt).eventually_le_const hρ] with y hy hc' hs'' hr
  change 0 < y at hy
  have hcut : 0 < 4 * coarseCutoff ω y * y := by unfold coarseCutoff; positivity
  have hthird := (tendsto_inv_nhdsGT_zero.const_mul_atTop hhalf).eventually
    (eventually_ge_atTop 1)
  filter_upwards [samples h (o.attach c),hs'',tendsto_inv_nhdsGT_zero.eventually hc',
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hy),hthird,
    mesh_zero.eventually_le_const hcut] with a hp hx' hc'' hsize hthree hlow t ht n hn hn' w hw
  have ha := hw.mesh
  have p := hp n hn hn' w hw
  have hceil := ceil_radius_le ha ((show a ≤ _ from hlow).trans hr)
  have hunit : 2 * ρ ≤ 1 := by linarith only [hρ']
  have hnear := o.coarse_change p g.gain hc'' hB (coarse_threshold hy ha hsize hr)
    (hceil.trans hunit) hceil h₂
  have hfar := o.lattice_change p j (hceil.trans hunit) hceil h₁
  have hmid := o.coarse_exterior (j := j) p hy hsize hr hρ hthree hx'
  have hinner :
      |readingCut ν ((coarse ν ω y j.polarization).value a⁻¹) w n t -
        readingCut ν ((coarse ν ω y j.polarization).value a⁻¹) w n 0| ≤ ε/4*a^3 := by
    rcases ht with rfl | rfl
    · rw [sub_self,abs_zero]
      positivity
    rw [abs_sub_comm]
    have hcut' := (ceil_radius_le ha hlow).trans
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
    exact o.coarse_change p g.gain hc'' hB
      (coarse_threshold hy ha hsize le_rfl) (hcut'.trans hunit) hcut' h₂
  exact (four_changes hinner hnear hmid hfar).trans_eq (by ring)

end StressTensor.Contact
end
