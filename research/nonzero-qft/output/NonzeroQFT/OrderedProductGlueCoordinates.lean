module

public import NonzeroQFT.OrderedProductCoordinates
public import NonzeroQFT.OrderedProductGlue

/-! Gluing on the ordered tubes in point and spatial coordinates. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Set

variable {ι κ H : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The positive-delay branches in curried coordinates glue on the zero-delay tube. -/
theorem exists_holomorphic_glue_of_real_trace_curry
    (U : ℝ → Set (ι → κ → ℂ)) (F : ℝ → (ι → κ → ℂ) → H) (f : (ι → κ → ℝ) → H)
    (hanti : Antitone U) (hopen : ∀ t > 0, IsOpen (U t))
    (hconvex : ∀ t > 0, Convex ℝ (U t))
    (hball : ∀ t > 0, ∃ (c : ι → κ → ℝ) (r : ℝ), 0 < r ∧
      Metric.ball (fun i k => (c i k : ℂ)) r ⊆ U t)
    (hcover : U 0 = ⋃ t, ⋃ (_ : 0 < t), U t)
    (hdiff : ∀ t > 0, DifferentiableOn ℂ (F t) (U t))
    (htrace : ∀ t > 0, ∀ x : ι → κ → ℝ, (fun i k => (x i k : ℂ)) ∈ U t →
      F t (fun i k => (x i k : ℂ)) = f x) :
    ∃ G, DifferentiableOn ℂ G (U 0) ∧ (∀ t > 0, EqOn G (F t) (U t)) ∧
      ∀ x : ι → κ → ℝ, (fun i k => (x i k : ℂ)) ∈ U 0 → G (fun i k => (x i k : ℂ)) = f x := by
  let e : (ι × κ → ℂ) ≃L[ℂ] (ι → κ → ℂ) := complexCurry
  have he : Isometry e := isometry_complexCurry
  let V (t : ℝ) := e ⁻¹' U t
  have hVball (t : ℝ) (ht : 0 < t) : ∃ (c : ι × κ → ℝ) (r : ℝ), 0 < r ∧
      Metric.ball (fun p => (c p : ℂ)) r ⊆ V t := by
    obtain ⟨c, r, hr, hc⟩ := hball t ht
    let center : ι × κ → ℝ := Function.uncurry c
    refine ⟨center, r, hr, fun z hz => hc ?_⟩
    have hdist : dist (e z) (e (fun p => (center p : ℂ))) < r :=
      (he.dist_eq _ _).trans_lt (Metric.mem_ball.mp hz)
    simpa only [Metric.mem_ball, e, complexCurry_real, center, Function.uncurry] using hdist
  have hVcover : V 0 = ⋃ t, ⋃ (_ : 0 < t), V t := by
    change e ⁻¹' U 0 = _
    rw [hcover]
    simp only [preimage_iUnion, V]
  obtain ⟨W, hW, hWbranch, hWtrace⟩ := exists_holomorphic_glue_of_real_trace V
    (fun t => F t ∘ e) (fun x => f (Function.curry x))
    (fun _ _ h => preimage_mono (hanti h))
    (fun t ht => (hopen t ht).preimage e.continuous)
    (fun t ht => (hconvex t ht).linear_preimage (e.toLinearEquiv.restrictScalars ℝ).toLinearMap)
    hVball hVcover
    (fun t ht => (hdiff t ht).comp e.toContinuousLinearMap.differentiable.differentiableOn
      (fun _ hz => hz))
    (fun t ht x hx => htrace t ht (Function.curry x) hx)
  have hinv (t : ℝ) : MapsTo e.symm (U t) (V t) := fun z hz => by
    change e (e.symm z) ∈ U t
    rwa [e.apply_symm_apply]
  refine ⟨W ∘ e.symm, hW.comp e.symm.toContinuousLinearMap.differentiable.differentiableOn (hinv 0),
    ?_, ?_⟩
  · intro t ht z hz
    simpa only [Function.comp_apply, e.apply_symm_apply] using hWbranch t ht (hinv t hz)
  · intro x hx
    exact hWtrace (Function.uncurry x) (hinv 0 hx)

end NonzeroQFT
end
