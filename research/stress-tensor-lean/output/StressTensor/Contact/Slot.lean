module

public import StressTensor.Contact.Stop
import StressTensor.Magnetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform errors for a single polarization and a translated packet.
The center, the box size, the packet and the integer shell may vary
after the scale constants have been chosen. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Mirror (Frame Character)
open StressTensor.Unit (Cell)
open StressTensor.Agreement (dyadicCost dyadicCost_pos ceil_radius_le)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ}
    {m n : ℕ} {R M a θ l ω δ τ : ℝ} {w : Fin m → Site → ℝ}
    {P : Cell} {o : Origin ν} {k : Frame}

abbrev Cutoff := ℝ → ℝ → ℕ

def total : Cutoff := fun _ _ => 0

def truncated : Cutoff := fun ρ a => ⌈ρ/a⌉₊

def Small (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (F G : ℝ → Observable) (u v : Cutoff) (p : Filter ℝ) : Prop :=
  ∀ (m : ℕ) {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ ρ in p, ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, 1 ≤ a*(n:ℝ) → a*(n:ℝ) ≤ L →
      ∀ w : Fin m → Site → ℝ, Packet w a (z a : ℝ) M →
        |readingCut ν (F a⁻¹) w n (u ρ a) - readingCut ν (G a⁻¹) w n (v ρ a)| ≤ ε*a^3

theorem samples (h : IsMagneticCFTLimit ν z μ W Δ) (c : Control ν ℓ m R M) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ n : ℕ, 1 ≤ a*(n:ℝ) → a*(n:ℝ) ≤ R →
      ∀ w : Fin m → Site → ℝ, Packet w a (z a : ℝ) M → Sample c a (z a : ℝ) n w 0 := by
  have hz := axial_unit h.1.1 h.2.1.nonzero (Δ := Δ) h.2.2.1
  filter_upwards [hz.eventually_le_const one_lt_two] with a ha n hn hn' w hw
  exact ⟨hn,hn',hw,fun _ _ => by simpa using zero_le_one.trans c.constant,
    c.growth a _ hw.mesh hw.unit ha⟩

theorem mesh_zero : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem cutoff_cost {C η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * (2*ρ)^η ≤ ε := by
  have ht : Tendsto (fun ρ : ℝ => C * (2*ρ)^η) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero,Real.zero_rpow hη.ne'] using
      (((mesh_zero.const_mul (2 : ℝ)).rpow_const (p := η) (Or.inr hη.le)).const_mul C)
  exact ht.eventually_le_const hε

theorem slot_removal (h : IsMagneticCFTLimit ν z μ W Δ)
    (hb : PredictionBound ν ℓ) (hr : Unit.Regime l ω δ τ)
    (hp : P.Size ν l ω) (hk : ∀ S, Character k (P.value S))
    (hc : Controlled ν P θ) (hθ : θ < o.exponent) :
    Small ν z P.value P.value total truncated (𝓝[>] 0) := by
  intro m L M hL hM ε hε
  obtain ⟨c⟩ := control hb m hL hM
  obtain ⟨B,hB,hb'⟩ := hc
  let C := B / c.P * (1 + m*(o.attach c).labelCost) * dyadicCost (o.exponent-θ)
  have hη := sub_pos.mpr hθ
  have hc' : 0 < C := by
    have := c.Ppos
    have := (o.attach c).label_pos
    have := dyadicCost_pos hη
    unfold C
    positivity
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      cutoff_cost (C := C) hη hε] with ρ hρ hρ' hrho
  change 0 < ρ at hρ
  change ρ ≤ 1/2 at hρ'
  have hs := hp.sublinear hr (show 0 < ρ/2 by positivity)
  filter_upwards [mesh_zero.eventually_le_const hρ,samples h (o.attach c),
    tendsto_inv_nhdsGT_zero.eventually hs,tendsto_inv_nhdsGT_zero.eventually hb']
    with a ha hm hs' hpa n hn hn' w hw
  have ha' := hw.mesh
  have hlow : 2 * P.radius a⁻¹ ≤ (⌈ρ/a⌉₊:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil (ρ/a))
    rw [div_eq_mul_inv]
    linarith only [hs']
  have hhigh := ceil_radius_le ha' ha
  have hu : a * (⌈ρ/a⌉₊:ℝ) ≤ 1 := hhigh.trans (by linarith only [hρ'])
  refine ((o.remove (hm n hn hn' w hw) hpa (hk _) hB hθ hlow hu)).trans ?_
  change C * a^3 * (a*(⌈ρ/a⌉₊:ℝ))^(o.exponent-θ) ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhigh hη.le) hc'.le).trans hrho)
    (by positivity)

end StressTensor.Contact
end
