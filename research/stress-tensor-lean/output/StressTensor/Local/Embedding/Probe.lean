module

public import StressTensor.Local.Embedding.Strong
public import StressTensor.Local.Grid.Double.Splice

/-! Strong convergence of magnetic windows, with arbitrary truncation
by a stable sequence of visible coordinates. No separation from the
mask or from its boundary is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Local.Grid.Double (U lift splice H)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ h : ℝ} {M : ℕ} {a : ℕ → ℝ} {s : ℕ → ℕ}
    {D : ℕ → Finset Site} {A B : Set (Point 2)}
    (hμ : IsMagneticCFTLimit ν z μ W Δ) (ha : Tendsto a atTop (𝓝[>] 0))
    (hs : Tendsto s atTop atTop) (hh : 0 < h)
    (ht : Tendsto (fun n => a n * (s n:ℝ)) atTop (𝓝 h))
    (hD : ∀ n, D n ⊆ Grid.Box (s n) M)

include hμ ha hs hh ht

theorem tendsto_selected (T : ∀ n, Finset ↥(D n))
    (hT : Grid.StableAlong s (fun n => (T n).image Subtype.val) B) (f : RealTest) :
    ∃ w : Grid.Physical, Tendsto (fun n => U (hD n) (Affine.select (T n)
      (Ward.probe (D n) (Affine.strength ν (s n)) z (a n) f) 0)) atTop (𝓝 w) ∧
      w =ᵐ[volume] B.indicator (fun x => Remote.factor h Δ * f (h • x)) := by
  have hR : Tendsto (fun n => (a n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp ha
  have hr : Tendsto (fun n => (s n:ℝ) / (a n)⁻¹) atTop (𝓝 h) := by
    simpa only [div_inv_eq_mul, mul_comm _ (_:ℝ)] using ht
  have hc := Remote.tendsto_scale hμ hR hr hh
  let v (n) := embed (hD n) (Affine.select (T n)
    (Ward.probe (D n) (Affine.strength ν (s n)) z (a n) f) 0)
  let K := |Remote.factor h Δ| + 1
  refine spatial_strong hs v (B := K * SchwartzMap.seminorm ℝ 0 0 f) ?_ ?_
  · filter_upwards [hT] with x hx
    have hpos : Tendsto (fun n => latticePoint (a n) ((Grid.grid (s n)).site x))
        atTop (𝓝 (h • x)) := by
      refine (ht.smul ((Affine.Rotated.sample_limit x).comp hs)).congr' ?_
      filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
      exact (rescale hn _ _).symm
    by_cases he : x ∈ B
    · rw [Set.indicator_of_mem he]
      refine (hc.mul ((f.continuous.tendsto _).comp hpos)).congr' ?_
      filter_upwards [hx,hs.eventually (eventually_gt_atTop 0)] with n htn hn
      unfold v
      rw [spatial_probe _ _ _ _ hn, ite_eq_left (htn.mpr he)]
      rfl
    rw [Set.indicator_of_notMem he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx,hs.eventually (eventually_gt_atTop 0)] with n htn hn
    unfold v
    rw [spatial_probe _ _ _ _ hn, ite_eq_right (mt htn.mp he)]
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hc.abs.eventually_le_const (lt_add_one _)] with n hn hk x
  unfold v
  rw [spatial_probe _ _ _ _ hn]
  split
  · rw [abs_mul]
    refine mul_le_mul hk ?_ (abs_nonneg _) (by unfold K; positivity)
    rw [← Real.norm_eq_abs]
    exact SchwartzMap.norm_le_seminorm ℝ f _
  rw [abs_zero]
  exact mul_nonneg (by unfold K; positivity) (apply_nonneg _ _)

variable (hA : Grid.StableAlong s D A) (T : ∀ n, Finset ↥(D n))
    (hT : Grid.StableAlong s (fun n => (T n).image Subtype.val) B) (f : RealTest)

include hA hT

theorem tendsto_split :
    ∃ x y : Grid.Physical, Tendsto (fun n => U (hD n) (Affine.select (T n)
      (Ward.probe (D n) (Affine.strength ν (s n)) z (a n) f) 0)) atTop (𝓝 x) ∧
      Tendsto (fun n => U (hD n) (Affine.select (T n) 0
        (Ward.probe (D n) (Affine.strength ν (s n)) z (a n) f))) atTop (𝓝 y) := by
  have hall : Grid.StableAlong s (fun n => (Finset.univ : Finset ↥(D n)).image Subtype.val) A := by
    have he (n : ℕ) : (Finset.univ : Finset ↥(D n)).image Subtype.val = D n := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j,hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
    simp only [he]
    exact hA
  obtain ⟨x,hx,_⟩ := tendsto_selected hμ ha hs hh ht hD T hT f
  obtain ⟨w,hw,_⟩ := tendsto_selected hμ ha hs hh ht hD (fun _ => Finset.univ) hall f
  refine ⟨x,w-x,hx,(hw.sub hx).congr fun n => ?_⟩
  rw [← map_sub]
  refine congrArg (U (hD n)) ?_
  ext i
  by_cases hi : i ∈ T n <;> simp [hi]

theorem tendsto_double :
    ∃ x : H, Tendsto (fun n => lift (hD n) (splice (T n)
      (Ward.probe (D n) (Affine.strength ν (s n)) z (a n) f)))
        atTop (𝓝 x) := by
  obtain ⟨x,y,hx,hy⟩ := tendsto_split hμ ha hs hh ht hD hA T hT f
  exact ⟨WithLp.toLp 2 (x,y),
    ((WithLp.prod_continuous_toLp 2 Grid.Physical Grid.Physical).tendsto (x,y)).comp
      (hx.prodMk_nhds hy)⟩

end StressTensor.Local.Embedding
end
