module

public import UniqueCFT.Lattice.Fusion.GhostAverage
public import UniqueCFT.Lattice.Fusion.Leg.Read
public import UniqueCFT.Lattice.Fusion.Leg.Box
public import UniqueCFT.Lattice.Mirror.Limit
import UniqueCFT.Lattice.Sharp.Support

/-!
# Thermodynamic limit of positive magnetic probes

The test meshes and the sites are fixed as the free box grows. Once the
box contains the supports, the two ghost fields read the normalized
magnetizations exactly. The comparison uses finite-cylinder convergence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (CriticalState NormalizationTest RealTest Site SpinConfiguration spinValue
  normalizedMagnetization)
open Mixing MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box BoxConfig latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (graph)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (sgn)
open scoped Topology

variable (ν : CriticalState) (p : NormalizationTest)
    {l r a b : ℝ} {f k : RealTest} {n m : ℕ}

theorem boxDose_linear (hf : WindowTest l r f) (hn : 0 < n) :
    ∀ᶠ N : ℕ in atTop, ∀ σ : BoxConfig N,
      (∑ i, boxDose ν p n f N i * sgn (σ i)) =
        normalizedMagnetization ν p (n : ℝ)⁻¹ (extendSpin (box N) σ) f := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r*n))]
    with N hN
  intro σ
  have hD (i : Site) (_ : l * n < (latticeRadius i : ℝ))
      (hi : (latticeRadius i : ℝ) < r * n) : i ∈ box N :=
    mem_box_iff_latticeRadius_le.mpr (Nat.cast_le.mp (hi.le.trans hN))
  rw [← dose_linear ν p hf hn hD, ← Finset.sum_coe_sort (box N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [boxDose, spinValue, extendSpin, dite_eq_left i.prop]
  rfl

private theorem both_local (hf : WindowTest l r f) (hn : 0 < n) :
    ∃ S, SpinLocal S (sinhReading ν p n f) ∧ SpinLocal S (coshReading ν p n f) := by
  obtain ⟨S,_,h⟩ := Coupling.exists_spin_local ν p (inv_pos.mpr (Nat.cast_pos.mpr hn)) hf.1
  exact ⟨S,fun x y he => congrArg Real.sinh (h x y he),
    fun x y he => congrArg Real.cosh (h x y he)⟩

private theorem denominator_pos {S : Finset Site} {F : SpinConfiguration → ℝ}
    (h : SpinLocal S F) (hF : ∀ σ, 1 ≤ F σ) :
    0 < ∫ σ, F σ ∂ν.val.toMeasure := by
  have hi := integral_mono (μ := ν.val.toMeasure) (integrable_const (1 : ℝ)) (h.integrable ν.val)
    (show (fun _ => (1 : ℝ)) ≤ F from hF)
  exact zero_lt_one.trans_le (by simpa using hi)

/-- Two ghost spins read the quotient of odd and even probe moments. -/
theorem tendsto_ghost (hf : WindowTest l r f) (hk : WindowTest a b k) (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun N => (ghost (graph (box N)) (boxDose ν p n f N) (boxDose ν p m k N)
      (boxDose_nonneg ν p hf n N) (boxDose_nonneg ν p hk m N)).corr Finset.univ
        (.inr false) (.inr true)) atTop (𝓝 (sinhQuotient ν p n m f k)) := by
  obtain ⟨S,hf₁,hf₂⟩ := both_local ν p hf hn
  obtain ⟨T,hk₁,hk₂⟩ := both_local ν p hk hm
  have hpos := denominator_pos ν
    ((hf₂.mono (show S ⊆ S ∪ T from Finset.subset_union_left)).mul
      (hk₂.mono Finset.subset_union_right)) (fun σ =>
        one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _))
  refine ((tendsto_box_pair ν hf₁ hk₁).div (tendsto_box_pair ν hf₂ hk₂) hpos.ne').congr' ?_
  filter_upwards [boxDose_linear ν p hf hn, boxDose_linear ν p hk hm] with N h₁ h₂
  rw [ghost_average]
  simp only [Pi.div_apply, sinhReading, coshReading, h₁, h₂]

private theorem spin_local (z : Site) :
    SpinLocal {z} (fun σ => spinValue σ z) := by
  intro σ τ he
  simp only [spinValue, he _ (Finset.mem_singleton_self z)]

private theorem site_sign {N : ℕ} {z : Site} (hz : z ∈ box N) (σ : BoxConfig N) :
    sgn (σ (atSite N z)) = spinValue (extendSpin (box N) σ) z := by
  simp only [spinValue, extendSpin, dite_eq_left hz, atSite]
  rfl

private theorem corr_swap {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph V E) (i j : V) :
    G.corr Finset.univ i j = G.corr Finset.univ j i := by
  simp only [ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph.corr,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.pair, add_comm]

theorem tendsto_ghost_inner (hf : WindowTest l r f) (hn : 0 < n) (z : Site) :
    Tendsto (fun N => (ghost (graph (box N)) (boxDose ν p n f N) 0
      (boxDose_nonneg ν p hf n N) le_rfl).corr Finset.univ
        (.inr false) (.inl (atSite N z))) atTop (𝓝 (sinhLeg ν p n f z)) := by
  obtain ⟨S,h₁,h₂⟩ := both_local ν p hf hn
  have hpos := denominator_pos ν h₂ (fun _ => Real.one_le_cosh _)
  refine ((tendsto_box_pair ν (spin_local z) h₁).div (tendsto_box_average ν h₂)
    hpos.ne').congr' ?_
  filter_upwards [boxDose_linear ν p hf hn, eventually_atSite z] with N h hz
  rw [corr_swap, ghost_average_inner]
  simp only [Pi.div_apply, sinhReading, coshReading, h, site_sign hz]

theorem tendsto_ghost_outer (hf : WindowTest l r f) (hn : 0 < n) (z : Site) :
    Tendsto (fun N => (ghost (graph (box N)) 0 (boxDose ν p n f N)
      le_rfl (boxDose_nonneg ν p hf n N)).corr Finset.univ
        (.inl (atSite N z)) (.inr true)) atTop (𝓝 (sinhLeg ν p n f z)) := by
  obtain ⟨S,h₁,h₂⟩ := both_local ν p hf hn
  have hpos := denominator_pos ν h₂ (fun _ => Real.one_le_cosh _)
  refine ((tendsto_box_pair ν (spin_local z) h₁).div (tendsto_box_average ν h₂)
    hpos.ne').congr' ?_
  filter_upwards [boxDose_linear ν p hf hn, eventually_atSite z] with N h hz
  rw [ghost_average_outer]
  simp only [Pi.div_apply, sinhReading, coshReading, h, site_sign hz]

end UniqueCFT.Fusion
end
