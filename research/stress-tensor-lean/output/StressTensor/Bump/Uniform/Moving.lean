module

public import StressTensor.Bump.Uniform.Tail
public import StressTensor.Bump.Uniform.Limit

/-! A moving test is allowed when all of its finite-order derivatives
converge uniformly on a common compact support. No derivative order of
the limiting functional is fixed in advance. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {L : ι → Reading}
    {G : ι → Window} {H : Window} {S : Reading}

def JetLimit (l : Filter ι) (G : ι → Window) (H : Window) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Jets (fun x => G i x - H x) N ε

theorem moving_error (hK : IsCompact K)
    (ho : ∀ᶠ i in l, LinearOn (L i) K tf ∧ FiniteOrder (L i) K tf)
    (hb : ∀ F, Test K tf F → ∃ B : ℝ, ∀ᶠ i in l, |L i F| ≤ B)
    (hG : ∀ᶠ i in l, Test K tf (G i)) (hH : Test K tf H) (hd : JetLimit l G H) :
    Tendsto (fun i => L i (G i) - L i H) l (𝓝 0) := by
  obtain ⟨N, C, hC, h⟩ := tail_bound hK ho hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hδ := div_pos hε hc
  filter_upwards [ho, hG, h, hd N _ hδ] with i hi hg hi' hj
  have hh := hi' _ (hg.sub hH 1) _ hδ.le (by simpa only [one_smul] using hj)
  rw [hi.1 _ _ hg hH, one_mul] at hh
  rw [Real.dist_eq, sub_zero]
  exact hh.trans_lt ((mul_lt_mul_of_pos_right (lt_add_one C) hδ).trans_eq
    (mul_div_cancel₀ ε hc.ne'))

theorem moving_limit (hK : IsCompact K)
    (ho : ∀ᶠ i in l, LinearOn (L i) K tf ∧ FiniteOrder (L i) K tf)
    (ht : ∀ F, Test K tf F → Tendsto (fun i => L i F) l (𝓝 (S F)))
    (hG : ∀ᶠ i in l, Test K tf (G i)) (hH : Test K tf H) (hd : JetLimit l G H) :
    Tendsto (fun i => L i (G i)) l (𝓝 (S H)) := by
  have hb (F) (hF : Test K tf F) : ∃ B : ℝ, ∀ᶠ i in l, |L i F| ≤ B :=
    ⟨_, (ht F hF).abs.eventually_le_const (lt_add_one _)⟩
  have he := (moving_error hK ho hb hG hH hd).add (ht H hH)
  simpa only [sub_add_cancel, zero_add] using he

theorem lattice_moving {m : ℕ} (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ι → ℝ × ℝ) (a : ι → ℝ) (f : ι → Fin m → RealTest) (hK : IsCompact K)
    (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ F, Test K tf F →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) F (f i)) l (𝓝 (S F)))
    (hG : ∀ᶠ i in l, Test K tf (G i)) (hH : Test K tf H) (hd : JetLimit l G H) :
    Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) (G i) (f i)) l (𝓝 (S H)) := by
  refine moving_limit (L := fun i F => smearedMoment ν z (ℓ i) (a i) F (f i))
    hK ?_ ht hG hH hd
  filter_upwards [h] with i hi
  obtain ⟨hl, C, hC, hb⟩ := lattice_regular ν z (ℓ i) hK hi.1 hi.2
  exact ⟨fun F G hF hG => hl F G hF.smooth hG.smooth hF.support hG.support,
    0, C, hC, fun F hF => hb F hF.smooth hF.support⟩

end StressTensor.Bump.Uniform
end
