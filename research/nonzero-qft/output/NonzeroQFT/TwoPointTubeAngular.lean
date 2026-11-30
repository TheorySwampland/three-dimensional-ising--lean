module

public import NonzeroQFT.TwoPointTubeGeometry
public import NonzeroQFT.TwoPointTubePair
public import NonzeroQFT.TwoPointTubeTrace
public import NonzeroQFT.RegularityNativeMirror

/-! The local complex-angle estimate for the actual two-point function. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom NonzeroQFT
open scoped Topology

/-- The real two-point profile on a coordinate angular orbit. -/
def twoPointAngularProfile (μ : FieldLaw) (i j : Fin 3) (x : Point 2) (s : ℝ) : ℂ :=
  (mollifiedDensity μ 2 ![0, (planeRotation i j s).mulVec x] : ℂ)

private theorem isUnitBumpAt_twoPointPair (i : Fin 3) (x : Point 2)
    (r : ℝ) (hr : 0 < r) (k : Fin 2) :
    IsUnitBumpAt (![ (coordinateFieldMirror i).reflectTest (unitBumpTest 0 r hr),
      shiftProbe x (unitBumpTest 0 r hr)] k) (![0, x] k) r := by
  have h := isUnitBumpAt_unitBumpTest (0 : Point 2) r hr
  fin_cases k
  · change IsUnitBumpAt ((coordinateFieldMirror i).reflectTest (unitBumpTest 0 r hr)) 0 r
    simpa only [map_zero] using h.reflect_of_isometry (coordinateFieldMirror_reflect_isometry i)
  · change IsUnitBumpAt (shiftProbe x (unitBumpTest 0 r hr)) x r
    simpa only [zero_add] using h.shift x

/-- The local strip through any angle with strictly positive time projection is
holomorphic, with the growth envelope in (A21). It comes from the actual finite
cone-supported packet measures and their shrinking reflected endpoint moments. -/
theorem IsProbeTangent.exists_twoPointAngularStrip_of_projection {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun k => (N k : ℝ)⁻¹) μ)
    {i j : Fin 3} (hij : i ≠ j) (x : Point 2) (t : ℝ)
    (hproj : 0 < (planeRotation i j t).mulVec x i) :
    ∃ (r B : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ B ∧
      DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s - t| < r → F s = twoPointAngularProfile μ i j x s) ∧
      ∀ z ∈ angularVerticalStrip t r,
        ‖F z‖ ≤ B * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  let Y (s : ℝ) := (planeRotation i j s).mulVec x
  let γ := Y t i / 2
  have hγ : 0 < γ := half_pos hproj
  have hc : Continuous fun s => Y s i := by
    simp only [Y, planeRotation, coordinatePlaneRotation_mulVec_left hij]
    fun_prop
  obtain ⟨r, hr, hgap⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds (show γ < Y t i from half_lt_self hproj))
  have hgap' (s : ℝ) (hs : |s - t| < r) : γ ≤ Y s i :=
    (show γ < Y s i from hgap (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).le
  let Z (z : ℂ) := twoPointTubeCoordinates i (complexPlaneAction i j z (fun k => (x k : ℂ)))
  have hdZ : Differentiable ℂ Z :=
    (differentiable_twoPointTubeCoordinates i).comp (differentiable_complexPlaneAction i j _)
  have hmargin : ∀ z ∈ angularVerticalStrip t r,
      γ * Real.exp (-|z.im|) ≤ coordinateTubeMargin 0 (Z z) := by
    intro z hz
    have htime := hgap' z.re hz
    have heq : coordinateTubeMargin 0 (Z z) = Y z.re i * Real.exp (-|z.im|) := by
      change coordinateTubeMargin 0 (twoPointTubeCoordinates i
        (complexPlaneAction i j z (fun k => (x k : ℂ)))) = _
      rw [show complexPlaneAction i j z (fun k => (x k : ℂ)) =
            complexPlaneAction i j ((z.re : ℂ) + z.im * Complex.I) (fun k => (x k : ℂ)) from
          congrArg (fun w => complexPlaneAction i j w (fun k => (x k : ℂ))) (Complex.re_add_im z).symm]
      exact coordinateTubeMargin_twoPointAngularChart hij x z.re z.im (hγ.le.trans htime)
    rw [heq]
    exact mul_le_mul_of_nonneg_right htime (Real.exp_nonneg _)
  obtain ⟨C, hC, hmom⟩ := ht.exists_mollifiedPair_inverseCube_bound
  obtain ⟨B, hB, F, hF, hreal, hbound⟩ :=
    twoPointAngularStrip_of_spectral_approximations
      (profile := twoPointAngularProfile μ i j x) hγ hC.le hdZ hmargin (by
        intro d hd hd₁
        obtain ⟨r', hr', hsmall, hr₀, σ, hcone, hrepr, hmass⟩ :=
          ht.exists_mollifiedPair_packetMeasures i hd
        let v : Point 2 := Pi.single i 1
        have hn : ‖d • v‖ = d := by
          simp [v, norm_smul, Pi.norm_single, Real.norm_of_nonneg hd.le]
        refine ⟨σ, hcone, fun n => ?_, fun s hs hds => ?_⟩
        · rw [hmass n]
          have hpos : 0 < ‖d • v‖ := by rw [hn]; exact hd
          have hle : ‖d • v‖ ≤ 1 := by rw [hn]; exact hd₁
          have hε : r' n ≤ ‖d • v‖ / 4 := by rw [hn]; exact hsmall n
          simpa only [hn] using hmom (d • v) hpos hle (hr' n) hε _
            (isUnitBumpAt_twoPointPair i (d • v) (r' n) (hr' n))
        · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j : Fin 2 => Y s (i.succAbove j))
          have hZreal : Z (s : ℂ) = ![((Y s i : ℝ) : ℂ), ((y 0 : ℝ) : ℂ), ((y 1 : ℝ) : ℂ)] := by
            dsimp only [Z]
            rw [complexPlaneAction_ofReal hij]
            funext k
            fin_cases k <;> rfl
          have hS : d < Y s i := by simpa [hZreal, coordinateTubeMargin_zero] using hds
          have hsep : Function.Injective (![0, Y s] : Config 2 2) := by
            have hne : Y s ≠ 0 := fun h => by
              have h' : Y s i = 0 := congrFun h i
              exact hγ.not_ge (h' ▸ hgap' s hs)
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all
          have hi : (d + (Y s i - d)) • v + coordinatePacketTransverse i y = Y s := by
            rw [show d + (Y s i - d) = Y s i by ring]
            exact coordinatePacketTransverse_split i (Y s)
          have hseq (n : ℕ) : spectralTubeTransform (σ n).toMeasure (twoPointTubeDelay d (Z s)) =
              (mixedMoment μ ![(coordinateFieldMirror i).reflectTest (unitBumpTest 0 (r' n) (hr' n)),
                shiftProbe (Y s) (unitBumpTest 0 (r' n) (hr' n))] : ℂ) := by
            have hzd : twoPointTubeDelay d (Z s) =
                ![((Y s i - d : ℝ) : ℂ), ((y 0 : ℝ) : ℂ), ((y 1 : ℝ) : ℂ)] := by
              rw [hZreal]
              funext k
              fin_cases k <;> simp [twoPointTubeDelay]
            rw [hzd, spectralTubeTransform_real]
            change packetEnergyFourier (σ n) _ _ = _
            rw [hrepr n _ (sub_nonneg.mpr hS.le) y, hi]
          simp_rw [hseq]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp
            (ht.tendsto_unitBumpMoment_twoPoint hsep r' hr' hr₀ _
              (fun n => isUnitBumpAt_twoPointPair i (Y s) (r' n) (hr' n))))
  exact ⟨r, B, F, hr, hB, hF, hreal, hbound⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
