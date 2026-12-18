module

public import StressTensor.Ward.Replacement
public import StressTensor.Magnetic

/-! Uniform estimates for all signed weights bounded by a magnetic
window and for weights supported within twice a given local radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (arm arm_pos)
open StressTensor.Contact (Growth growth amplitude amplitude_multiple physicalBox)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ R a Z M C : ℝ} {s t k : ℕ}

theorem amplitude_small (hg : Growth ν a Z R M) (ht : 0 < t) (hu : a*t ≤ 1) :
    amplitude ν a Z t ≤ M * (a*t)^(9/4:ℝ) := by
  have ha := hg.mesh
  have hv := hg.variation ht hu (le_refl (1/4:ℝ))
  calc
    _ = (a*t)^2 * (a*t * (Z * arm ν t)) := by unfold amplitude; ring
    _ ≤ (a*t)^2 * (M * (a*t)^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_natCast (a*t) 2, ← Real.rpow_add (by positivity)]
      norm_num

structure Envelope (ν : CriticalState) (D : Finset Site) (s k : ℕ) (a P C : ℝ) : Prop where
  positive : 0 < C
  full : ∀ w : Site → ℝ, (∀ x ∈ D, |w x| ≤ P) → Leg ν D s k w C
  near : ∀ (o : Site) (n : ℕ), s ≤ n → a*n ≤ 1 → ∀ (w : Site → ℝ) (e : ℝ), 0 < e →
    (∀ x ∈ D, |w x| ≤ e*P) → (∀ x ∈ D, 2*n < latticeRadius (x-o) → w x = 0) →
      Leg ν D s k w (C * e * (a*n)^(9/4:ℝ))

def ceiling (a Z M : ℝ) := Z * a^3 * M

theorem envelope (h : IsMagneticCFTLimit ν z μ W Δ) (hk : 0 < k)
    (hR : 1 ≤ R) (hM : 0 < M) :
    ∃ C > 0, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, 0 < s → s ≤ ⌊R/a⌋₊ →
      Envelope ν (physicalBox R a) s k a (ceiling a (z a) M) C := by
  obtain ⟨A,hA,hg⟩ := growth ν hR
  obtain ⟨K,hK,hl⟩ := leg_bound ν hk
  let C := max (K*M*(R^3*A)) (8*K*M*A)
  have hc : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C,hc,?_⟩
  have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), (z a:ℝ) * arm ν ⌊1/a⌋₊ ≤ 2 :=
    (axial_unit h.1.1 h.2.1.nonzero h.2.2.1).eventually_le_const one_lt_two
  filter_upwards [self_mem_nhdsWithin,hh] with a ha hz
  change 0 < a at ha
  have hZ := (z a).property
  have hg' := hg a (z a) ha hZ hz
  have hp : 0 < ceiling a (z a) M := by unfold ceiling; positivity
  intro s hs hs'
  refine ⟨hc,?_,?_⟩
  · intro w hw
    have he (x : Site) (hx : x ∈ physicalBox R a) (ht : ⌊R/a⌋₊ < latticeRadius (x-0)) :
        w x = 0 := by
      rw [sub_zero] at ht
      exact False.elim (ht.not_ge (mem_box_iff_latticeRadius_le.mp hx))
    refine (hl s _ hs hs' _ _ _ hp w hw he).mono ?_
    have hr := zero_lt_one.trans_le hR
    have hu : a * (⌊R/a⌋₊:ℝ) ≤ R := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
    refine le_trans ?_ (le_max_left ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg'.amplitude_le (hs.trans_le hs') hu)
      (mul_nonneg hK.le hM.le))
    exact le_of_eq (by unfold ceiling amplitude;ring)
  intro o n hsn hu w e he hw ho
  have hn := hs.trans_le hsn
  refine (hl s (2*n) hs (hsn.trans (by omega)) _ o _ (mul_pos he hp) w hw ho).mono ?_
  have hm := (amplitude_multiple ν ha hZ (by decide : (0:ℕ)<2) n).trans
    (mul_le_mul_of_nonneg_left (amplitude_small hg' hn hu) (by positivity))
  calc
    _ = K * e * M * amplitude ν a (z a) (2*n) := by unfold ceiling amplitude; ring
    _ ≤ K * e * M * (((2:ℕ):ℝ)^3 * (A * (a*n)^(9/4:ℝ))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 8*K*M*A * e * (a*n)^(9/4:ℝ) := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) he.le)
      (by positivity)

end StressTensor.Ward
end
