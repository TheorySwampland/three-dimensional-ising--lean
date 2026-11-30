module

public import NonzeroQFT.TwoPointTubeAngular
public import NonzeroQFT.TwoPointTubeSymmetry
public import NonzeroQFT.AngularRigidity

/-! The quarter-turn period and the cubic short-distance exponent force
all separated two-point angular profiles to be constant. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter OsterwalderSchraderAxiom

private theorem injective_finTwo_pair {x : Point 2} (hx : x ≠ 0) :
    Function.Injective (![0, x] : Config 2 2) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private theorem planeRotation_quarterTurn_advance {i j : Fin 3} (hij : i ≠ j) (x : Point 2) (s : ℝ) :
    let Y (u : ℝ) := (planeRotation i j u).mulVec x
    Y (s + Real.pi / 2) i = -Y s j ∧ Y (s + Real.pi / 2) j = Y s i := by
  dsimp only
  rw [add_comm s (Real.pi / 2), planeRotation_add hij, ← Matrix.mulVec_mulVec]
  constructor
  · simp [planeRotation, coordinatePlaneRotation_mulVec_left hij]
  · simp [planeRotation, coordinatePlaneRotation_mulVec_right hij]

private theorem exists_quarterTurn_positive {i j : Fin 3} (hij : i ≠ j) {x : Point 2}
    (hx : x i ≠ 0 ∨ x j ≠ 0) (s : ℝ) :
    ∃ k : ℕ, 0 < (planeRotation i j (s + k • (Real.pi / 2))).mulVec x i := by
  let Y (u : ℝ) := (planeRotation i j u).mulVec x
  let T := Real.pi / 2
  have hstep (u : ℝ) : Y (u + T) i = -Y u j ∧ Y (u + T) j = Y u i :=
    planeRotation_quarterTurn_advance hij x u
  have hy : Y s i ≠ 0 ∨ Y s j ≠ 0 := by
    by_contra! h
    have hi : Real.cos s * Y s i + Real.sin s * Y s j = x i := by
      simp only [Y, planeRotation, coordinatePlaneRotation_mulVec_left hij,
        coordinatePlaneRotation_mulVec_right hij]
      calc
        _ = (Real.cos s ^ 2 + Real.sin s ^ 2) * x i := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
    have hj : -Real.sin s * Y s i + Real.cos s * Y s j = x j := by
      simp only [Y, planeRotation, coordinatePlaneRotation_mulVec_left hij,
        coordinatePlaneRotation_mulVec_right hij]
      calc
        _ = (Real.cos s ^ 2 + Real.sin s ^ 2) * x j := by ring
        _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
    simp [h.1, h.2] at hi hj
    exact hx.elim (fun hxi => hxi hi.symm) (fun hxj => hxj hj.symm)
  rcases lt_trichotomy 0 (Y s i) with hi | hi | hi
  · exact ⟨0, by simpa using hi⟩
  · have hj : Y s j ≠ 0 := hy.resolve_left (by simp [← hi])
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · refine ⟨1, ?_⟩
      change 0 < Y (s + (1 : ℕ) • T) i
      rwa [one_nsmul, (hstep s).1, neg_pos]
    · refine ⟨3, ?_⟩
      change 0 < Y (s + (3 : ℕ) • T) i
      rw [show s + (3 : ℕ) • T = ((s + T) + T) + T by simp [nsmul_eq_mul]; ring,
        (hstep ((s + T) + T)).1, (hstep (s + T)).2, (hstep s).1, neg_neg]
      exact hpos
  · refine ⟨2, ?_⟩
    change 0 < Y (s + (2 : ℕ) • T) i
    rw [show s + (2 : ℕ) • T = (s + T) + T by simp [nsmul_eq_mul]; ring,
      (hstep (s + T)).1, (hstep s).2, neg_pos]
    exact hi

private theorem twoPointAngularProfile_periodic {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun a => (N a : ℝ)⁻¹) μ)
    {i j : Fin 3} (hij : i ≠ j) {x : Point 2} (hx : x ≠ 0) :
    Function.Periodic (twoPointAngularProfile μ i j x) (Real.pi / 2) := by
  intro s
  let Y := (planeRotation i j s).mulVec x
  have hY : Y ≠ 0 := by
    intro h
    let A := planeRotation i j s
    let R := rotationPointEquiv A (planeRotation_orthogonal hij s)
    apply hx (R.injective ?_)
    change A.mulVec x = A.mulVec 0
    simpa [Y, A] using h
  unfold twoPointAngularProfile
  apply congrArg Complex.ofReal
  rw [add_comm s (Real.pi / 2), planeRotation_add hij, ← Matrix.mulVec_mulVec]
  have h := ht.mollifiedDensity_twoPoint_quarterTurn hij (injective_finTwo_pair hY)
  convert h using 2
  funext k
  fin_cases k <;> simp [Y]

/-- The difference-coordinate two-point density is invariant under every
real rotation in a coordinate plane. -/
theorem IsProbeTangent.mollifiedDensity_twoPoint_rotation_from_zero
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun a => (N a : ℝ)⁻¹) μ)
    {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (x : Point 2) :
    mollifiedDensity μ 2 ![0, (planeRotation i j θ).mulVec x] = mollifiedDensity μ 2 ![0, x] := by
  by_cases hx : x i ≠ 0 ∨ x j ≠ 0
  · have hx' : x ≠ 0 := by intro h; simp [h] at hx
    let profile := twoPointAngularProfile μ i j x
    let T := Real.pi / 2
    have hT : 0 < T := by dsimp [T]; positivity
    have hp : Function.Periodic profile T := twoPointAngularProfile_periodic ht hij hx'
    have hlocal : LocalAngularStripEstimate profile := by
      intro s
      obtain ⟨k, hpos⟩ := exists_quarterTurn_positive hij hx s
      let δ : ℝ := k • T
      obtain ⟨r, B, F, hr, hB, hF, htrace, hbound⟩ :=
        ht.exists_twoPointAngularStrip_of_projection hij x (s + δ) hpos
      have hmap : Set.MapsTo (fun z : ℂ => z + (δ : ℂ)) (angularVerticalStrip s r)
          (angularVerticalStrip (s + δ) r) := by
        intro z hz
        simpa only [mem_angularVerticalStrip, Complex.add_re, Complex.ofReal_re,
          add_sub_add_right_eq_sub] using hz
      refine ⟨r, B, (fun z => F (z + (δ : ℂ))), hr, hB,
        hF.comp ((differentiable_id.add_const _).differentiableOn) hmap, ?_, ?_⟩
      · intro u hu
        have hu' : |u + δ - (s + δ)| < r := by simpa using hu
        change F ((u : ℂ) + (δ : ℂ)) = profile u
        rw [← Complex.ofReal_add, htrace _ hu']
        exact (hp.nsmul k) u
      · intro z hz
        simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hbound _ (hmap hz)
    obtain ⟨G, C, hC, hG, htrace, hbound⟩ := hlocal.entire hT hp
    have hpreal : Function.Periodic (fun t : ℝ => G (t : ℂ)) T := by
      intro t
      simpa only [htrace] using hp t
    have hpG := periodic_of_real_periodic
      (Complex.analyticOnNhd_univ_iff_differentiable.2 hG) hpreal
    have hconst := entire_eq_of_quarterTurn_of_angular_bound hC hG hpG hbound (θ : ℂ)
    apply Complex.ofReal_injective
    simpa [twoPointAngularProfile, profile, ← Complex.ofReal_zero, htrace, planeRotation_zero hij]
      using hconst
  · push Not at hx
    have hrot : (planeRotation i j θ).mulVec x = x := by
      ext k
      rcases eq_or_ne k i with rfl | hi
      · simp [planeRotation, coordinatePlaneRotation_mulVec_left hij, hx.1, hx.2]
      rcases eq_or_ne k j with rfl | hj
      · simp [planeRotation, coordinatePlaneRotation_mulVec_right hij, hx.1, hx.2]
      · simp [planeRotation, coordinatePlaneRotation_mulVec_other hi hj]
    rw [hrot]

/-- Every separated two-point density of the selected reciprocal-mesh tangent
is invariant under all real rotations in each coordinate plane. -/
theorem IsProbeTangent.mollifiedDensity_twoPoint_planeRotation
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun a => (N a : ℝ)⁻¹) μ)
    (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (x : Config 2 2) (hx : Function.Injective x) :
    mollifiedDensity μ 2 (planeConfigRotation i j hij θ x) = mollifiedDensity μ 2 x := by
  let A := planeRotation i j θ
  let R := rotationPointEquiv A (planeRotation_orthogonal hij θ)
  have hrot : Function.Injective (fun k => A.mulVec (x k)) := R.injective.comp hx
  have hleft := ht.mollifiedDensity_twoPoint_translate hrot (-(A.mulVec (x 0)))
  have hright := ht.mollifiedDensity_twoPoint_translate hx (-x 0)
  have hL : (fun k => A.mulVec (x k) + -(A.mulVec (x 0))) =
      ![0, A.mulVec (x 1 - x 0)] := by
    funext k
    fin_cases k
    · simp
    · change A.mulVec (x 1) + -(A.mulVec (x 0)) = A.mulVec (x 1 - x 0)
      rw [Matrix.mulVec_sub, sub_eq_add_neg]
  have hR : (fun k => x k + (-x 0)) = ![0, x 1 - x 0] := by
    funext k
    fin_cases k <;> simp [sub_eq_add_neg]
  rw [hL] at hleft
  rw [hR] at hright
  change mollifiedDensity μ 2 (fun k => A.mulVec (x k)) = _
  exact hleft.symm.trans ((ht.mollifiedDensity_twoPoint_rotation_from_zero hij θ (x 1 - x 0)).trans hright)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
