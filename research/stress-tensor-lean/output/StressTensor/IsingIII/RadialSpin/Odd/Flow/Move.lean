module

public import StressTensor.IsingIII.RadialSpin.Odd.Flow.Append
import StressTensor.Shear.Matrix.Continuous

/-! Radial motion acts on a magnetic product by moving every center and
radius together and multiplying by one scaling weight per slot. The
strict inequalities for both groups persist for a time interval. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation Density
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {u : Space μ} {n m : ℕ}

theorem move_insert (d : ℝ) (u : Space μ) (x : Point 2) (s : ℝ) (hr : 0 < r) :
    move hs s (insertAt hμ hs d u x r) = Real.exp (-s) ^ d •
      insertAt hμ hs d u (Real.exp (-s) • x) (Real.exp (-s) * r) := by
  simpa only [place_apply, shiftLp_zero, Real.log_exp, neg_neg, zero_add] using
    insert_place hμ hs d u 0 x (Real.exp_pos (-s)) hr

theorem move_magneticProduct (hu : Mode hs Δ u) (y : Config 2 n) (s : ℝ) (hr : 0 < r) :
    move hs s (magneticProduct hμ hs u hu y r) =
      (Real.exp (-s) ^ Δ) ^ n • magneticProduct hμ hs u hu
        (fun i => Real.exp (-s) • y i) (Real.exp (-s) * r) := by
  let c := Real.exp (-s)
  have hi : ∀ᵐ ω ∂μ.toMeasure, ∀ i,
      insertAt hμ hs Δ u (y i) r (UniqueCFT.Radial.sample Δ s ω) =
      c ^ Δ * insertAt hμ hs Δ u (c • y i) (c * r) ω := by
    refine ae_all_iff.mpr fun i => ?_
    refine (move_ae hs s (insertAt hμ hs Δ u (y i) r)).symm.trans ?_
    rw [move_insert hμ hs Δ u (y i) s hr]
    exact Lp.coeFn_smul _ _
  apply Lp.ext
  refine ((move_ae hs s _).trans ((sample_preserving hs s).quasiMeasurePreserving.ae_eq_comp
    (magneticProduct_ae hμ hs hu y r))).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [hi, magneticProduct_ae hμ hs hu (fun i => c • y i) (c * r)] with ω hw he
  change (∏ i, insertAt hμ hs Δ u (y i) r (UniqueCFT.Radial.sample Δ s ω)) =
    (c ^ Δ) ^ n * magneticProduct hμ hs u hu (fun i => c • y i) (c * r) ω
  rw [he]
  simp only [hw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

variable {y : Config 2 n} {z' : Config 2 m}

/-- Positive and negative radial times are both allowed near zero. -/
theorem flow_moving_apart (hy : FlowGroup y r (inside (1/16))) (hz : FlowGroup z' t (outside 1)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j, i ≠ j →
      4 * (Fin.append (fun _ : Fin n => Real.exp (-s) * r) (fun _ : Fin m => t) i +
        Fin.append (fun _ : Fin n => Real.exp (-s) * r) (fun _ : Fin m => t) j) <
        radius (Fin.append (fun k => Real.exp (-s) • y k) z' i -
          Fin.append (fun k => Real.exp (-s) • y k) z' j) := by
  let x := fun (s : ℝ) => Fin.append (fun k => Real.exp (-s) • y k) z'
  let w := fun (s : ℝ) => Fin.append (fun _ : Fin n => Real.exp (-s) * r) (fun _ : Fin m => t)
  have hc (i : Fin (n+m)) : Continuous (fun s => x s i) := by
    cases i using Fin.addCases <;> simp only [x, Fin.append_left, Fin.append_right] <;> fun_prop
  have hd (i : Fin (n+m)) : Continuous (fun s => w s i) := by
    cases i using Fin.addCases <;> simp only [w, Fin.append_left, Fin.append_right] <;> fun_prop
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn => (hn hij).elim
  have he : 4 * (w 0 i + w 0 j) < radius (x 0 i - x 0 j) := by
    simpa only [w, x, neg_zero, Real.exp_zero, one_smul, one_mul] using flow_radius_apart hy hz i j hij
  have hr := ((continuous_const.mul ((hd i).add (hd j))).tendsto 0).eventually_lt
    ((Shear.Element.radius_continuous.comp ((hc i).sub (hc j))).tendsto 0) he
  exact hr.mono fun _ h _ => h

end StressTensor.IsingIII.RadialSpin.Odd
