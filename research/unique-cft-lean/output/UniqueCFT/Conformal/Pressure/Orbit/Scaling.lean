module

public import UniqueCFT.Conformal.Pressure.Cost.Limit
public import UniqueCFT.Conformal.Modular.Borchers

/-! Real covariance of a translation by a unitary passes to the heat
axis by boundary uniqueness. The positive generator form therefore
rescales on every vector, also when its value is infinite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular Geometry.Wedge Diamond.Domain Filter
open scoped Topology ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Flow (Motion H)} {A : TubeAxis H} {a : ℝ} {W : Motion H}

theorem heat_intertwine (hA : ∀ t : ℝ, ∀ x, A.act t x = U t x) (ha : 0 < a)
    (h : ∀ s : ℝ, U s * W = W * U (a*s)) {u : ℝ} (hu : 0 ≤ u) (x : H) :
    heat A u (W x) = W (heat A (a*u) x) := by
  have he := (A.upper (W x)).unique
    (((A.upper x).scale ha).map W.toContinuousLinearEquiv.toContinuousLinearMap
      (fun y => (W.norm_map y).le))
    (fun s => by
      change A.act s (W x) = W (A.act (a * (s : ℂ)) x)
      rw [← Complex.ofReal_mul,hA,hA]
      exact DFunLike.congr_fun (h s) x)
    (show 0 ≤ (vertical u).im by simpa using hu)
  rw [heat, heat, he, vertical, vertical, Complex.ofReal_mul, mul_assoc]
  rfl

theorem cost_intertwine (hA : ∀ t : ℝ, ∀ x, A.act t x = U t x) (ha : 0 < a)
    (h : ∀ s : ℝ, U s * W = W * U (a*s)) (x : H) :
    cost A (W x) = ENNReal.ofReal a * cost A x := by
  have ht : Tendsto (fun u : ℝ => a*u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun u : ℝ => a*u) (𝓝[>] 0) (𝓝 (a*0)) from
          Tendsto.mul tendsto_const_nhds nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos ha hu
  apply tendsto_nhds_unique_of_eventuallyEq (rate_tendsto hA (W x))
    (ENNReal.Tendsto.const_mul ((rate_tendsto hA x).comp ht) (Or.inr ENNReal.ofReal_ne_top))
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, rate, loss, heat_intertwine hA ha h (show 0 < u from hu).le,
    W.inner_map_map, W.norm_map, ← ENNReal.ofReal_mul ha.le, ← mul_div_assoc,
    mul_div_mul_left _ _ ha.ne']

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H}

theorem HST.cost_motion (h : HST M Ω U A) (t : ℝ) (ψ : H) :
    cost A (motion (standard h.cyclic h.dual) t ψ) =
      ENNReal.ofReal (Real.exp (-t)) * cost A ψ := by
  apply cost_intertwine (W := unitary (standard h.cyclic h.dual) t)
    h.positive (Real.exp_pos (-t)) _ ψ
  intro s
  have hb := borchers_scale h.cyclic h.dual h.positive h.fix h.half (Real.exp_pos t)
    (Real.exp (-t)*s)
  rw [Real.log_exp, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hb
  exact hb.symm

end UniqueCFT.Entropy.Pressure
end
