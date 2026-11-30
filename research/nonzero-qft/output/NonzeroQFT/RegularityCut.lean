module

public import NonzeroQFT.RegularityMoment
import NonzeroQFT.CurrentStep
import NonzeroQFT.HankelNormal
import NonzeroQFT.Moment
import NonzeroQFT.MomentWeighted
import NonzeroQFT.RegularityCauchy
import NonzeroQFT.WickGrowth

/-! Local control of the mollified moments under coordinate-cut displacements. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set

/-- A coordinate mirror changes the sign of exactly one coordinate. -/
theorem coordinateFieldMirror_reflect_apply (i j : Fin 3) (x : Point 2) :
    (coordinateFieldMirror i).reflect x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [coordinateFieldMirror, h]

/-- The coordinate reflection preserves the distance on physical points. -/
theorem coordinateFieldMirror_reflect_isometry (i : Fin 3) :
    Isometry (coordinateFieldMirror i).reflect := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  have hcoord (j : Fin 3) :
      dist ((coordinateFieldMirror i).reflect x j) ((coordinateFieldMirror i).reflect y j) =
        dist (x j) (y j) := by
    by_cases h : j = i
    · simp [coordinateFieldMirror_reflect_apply, h, Real.dist_eq]
    · simp [coordinateFieldMirror_reflect_apply, h]
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (hcoord j).trans_le (dist_le_pi_dist x y j)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (hcoord j).symm.trans_le (dist_le_pi_dist _ _ j)

/-- Reflected centers and original centers are distinct when the original centers
are distinct and lie strictly on the positive side of the coordinate mirror. -/
theorem coordinateFieldMirror_injective_reflected_append (i : Fin 3) {n : ℕ}
    {x : Fin n → Point 2} (hx : Function.Injective x) (hpos : ∀ j, 0 < x j i) :
    Function.Injective (Fin.append (fun j => (coordinateFieldMirror i).reflect.symm (x j)) x) := by
  let m := coordinateFieldMirror i
  apply Fin.append_injective_iff.mpr
  refine ⟨m.reflect.symm.injective.comp hx, hx, fun j k heq => ?_⟩
  have heq' : x j = m.reflect (x k) := by
    calc
      x j = m.reflect (m.reflect.symm (x j)) := (m.reflect.apply_symm_apply _).symm
      _ = m.reflect (x k) := congrArg m.reflect heq
  have hc := congrFun heq' i
  change x j i = (coordinateFieldMirror i).reflect (x k) i at hc
  rw [coordinateFieldMirror_reflect_apply, ite_eq_left rfl] at hc
  linarith only [hc, hpos j, hpos k]

private theorem IsUnitBumpAt.recenter {f : RealTest} {x y : Point 2} {r R : ℝ}
    (hf : IsUnitBumpAt f x r) (hxy : dist x y + r ≤ R) : IsUnitBumpAt f y R := by
  refine ⟨hf.nonneg, hf.mass, fun w hw => Metric.mem_closedBall.mpr ?_⟩
  calc
    dist w y ≤ dist w x + dist x y := dist_triangle _ _ _
    _ ≤ R := by linarith [Metric.mem_closedBall.mp (hf.support hw)]

private theorem IsUnitBumpAt.reflect_of_isometry {m : FieldMirror} (hm : Isometry m.reflect)
    {f : RealTest} {x : Point 2} {r : ℝ} (hf : IsUnitBumpAt f x r) :
    IsUnitBumpAt (m.reflectTest f) (m.reflect x) r := by
  refine ⟨fun z => hf.nonneg (m.reflect z), (m.integral_reflectTest f).trans hf.mass, ?_⟩
  intro z hz
  have hd : dist (m.reflect z) x ≤ r := Metric.mem_closedBall.mp (hf.support hz)
  have he : dist (m.reflect z) x = dist z (m.reflect x) := by
    simpa only [m.reflect_involutive x] using hm.dist_eq z (m.reflect x)
  exact Metric.mem_closedBall.mpr (he ▸ hd)

private theorem shiftProbe_comp (v w : Point 2) (f : RealTest) :
    shiftProbe v (shiftProbe w f) = shiftProbe (w + v) f := by
  apply SchwartzMap.ext
  intro x
  simp only [shiftProbe_apply, sub_sub, add_comm v w]

private theorem FieldMirror.reflectTest_reflectTest (m : FieldMirror) (f : RealTest) :
    m.reflectTest (m.reflectTest f) = f :=
  SchwartzMap.ext fun x => by simp only [FieldMirror.reflectTest_apply, m.reflect_involutive x]

private theorem mixedMoment_reindex (μ : FieldLaw) {k n : ℕ}
    (f : Fin n → RealTest) (e : Fin k ≃ Fin n) :
    mixedMoment μ (fun j => f (e j)) = mixedMoment μ f := by
  unfold mixedMoment
  congr 1
  funext ω
  exact Equiv.prod_comp e (fun j => ω (f j))

private theorem mollifiedMoment_translate {μ : FieldLaw} (hT : TranslationInvariantMoments μ)
    {n : ℕ} (x : Config 2 n) (w : Point 2) (ε : ℝ) (hε : 0 < ε) :
    mollifiedMoment μ (fun j => x j + w) ε hε = mollifiedMoment μ x ε hε := by
  simpa only [mollifiedMoment, shiftProbe_comp] using
    hT n (fun j => shiftProbe (x j) (unitBumpTest 0 ε hε)) w

private theorem exists_cut_reindex {n : ℕ} (S : Set (Fin n)) :
    ∃ (k l : ℕ) (e : Fin (k + l) ≃ Fin n),
      (∀ j, e (Fin.castAdd l j) ∉ S) ∧ (∀ j, e (Fin.natAdd k j) ∈ S) := by
  classical
  let eL := (Fintype.equivFin (Sᶜ : Set (Fin n))).symm
  let eR := (Fintype.equivFin S).symm
  let e := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr eL eR).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S)))
  refine ⟨_, _, e, ?_, ?_⟩
  · intro j
    simpa only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl, Equiv.Set.sumCompl_apply_inr] using
        (Set.mem_compl_iff _ _).mp (eL j).property
  · intro j
    simp [e]

open Classical in
/-- A strict coordinate cut at a separated configuration gives a common half-plane and
bound for the holomorphic right-cluster displacement, locally about that configuration
and uniformly over sufficiently small mollifier radii. -/
theorem IsProbeTangent.exists_local_mollifiedMoment_cut_extension
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (i : Fin 3) (S : Set (Fin n))
    (a : ℝ) (hleft : ∀ j ∉ S, x j i < a) (hright : ∀ j ∈ S, a < x j i) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (y : Config 2 n), dist y x ≤ η →
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ η →
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧
          (∀ t : ℝ, -δ < t →
            G t = (mollifiedMoment μ (fun j => y j + if j ∈ S then t • Pi.single i 1 else 0)
              ε hε : ℂ)) ∧
          ∀ z, -δ < z.re → ‖G z‖ ≤ B := by
  obtain ⟨k, l, e, heL, heR⟩ := exists_cut_reindex S
  let m := coordinateFieldMirror i
  let v : Point 2 := Pi.single i 1
  let w : Point 2 := -(a • v)
  let L (j : Fin k) := m.reflect (x (e (Fin.castAdd l j)) + w)
  let R (j : Fin l) := x (e (Fin.natAdd k j)) + w
  have hwi : w i = -a := by simp [w, v, Pi.smul_apply]
  have hL (j : Fin k) : 0 < m.level (L j) := by
    change 0 < (coordinateFieldMirror i).reflect (x (e (Fin.castAdd l j)) + w) i
    rw [coordinateFieldMirror_reflect_apply, ite_eq_left rfl, Pi.add_apply, hwi]
    linarith only [hleft _ (heL j)]
  have hR (j : Fin l) : 0 < m.level (R j) := by
    change 0 < (x (e (Fin.natAdd k j)) + w) i
    rw [Pi.add_apply, hwi]
    linarith only [hright _ (heR j)]
  have htranslate : Function.Injective (fun z : Point 2 => z + w) :=
    fun _ _ h => add_right_cancel h
  have hLi : Function.Injective L :=
    m.reflect.injective.comp (htranslate.comp (hx.comp (e.injective.comp (Fin.castAdd_injective k l))))
  have hRi : Function.Injective R :=
    htranslate.comp (hx.comp (e.injective.comp (Fin.natAdd_injective l k)))
  obtain ⟨δ, hδ, r, hr, B, hB, hBnd⟩ := ht.uniform_mollified_cluster_extension m
    (coordinate_isForwardNormal i) L R hL hR
    (coordinateFieldMirror_injective_reflected_append i hLi hL)
    (coordinateFieldMirror_injective_reflected_append i hRi hR)
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hT := translationInvariantMoments_of_tangent ν selectionProbe ht.1 hw
    (ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1))
  let η := r / 2
  have hη : 0 < η := half_pos hr
  refine ⟨δ, hδ, η, hη, B, hB, ?_⟩
  intro y hy ε hε hεη
  have hyj (j : Fin n) : dist (y j) (x j) ≤ η := (dist_pi_le_iff hη.le).mp hy j
  let b := unitBumpTest 0 ε hε
  let F (j : Fin k) := m.reflectTest (shiftProbe (y (e (Fin.castAdd l j)) + w) b)
  let G (j : Fin l) := shiftProbe (y (e (Fin.natAdd k j)) + w) b
  have hb (z : Point 2) : IsUnitBumpAt (shiftProbe z b) z ε := by
    simpa only [zero_add] using (isUnitBumpAt_unitBumpTest 0 ε hε).shift z
  have hm : Isometry m.reflect := coordinateFieldMirror_reflect_isometry i
  have hsupp (j : Fin n) : dist (y j + w) (x j + w) + ε ≤ r := by
    rw [dist_add_right]
    calc
      dist (y j) (x j) + ε ≤ η + η := add_le_add (hyj j) hεη
      _ = r := by dsimp [η]; ring
  have hF (j : Fin k) : IsUnitBumpAt (F j) (L j) r := by
    refine ((hb _).reflect_of_isometry hm).recenter ?_
    simpa only [L, hm.dist_eq] using hsupp (e (Fin.castAdd l j))
  have hG (j : Fin l) : IsUnitBumpAt (G j) (R j) r :=
    (hb _).recenter (hsupp (e (Fin.natAdd k j)))
  have hformula (s : ℝ) :
      mollifiedMoment μ (fun j => y j + if j ∈ S then s • v else 0) ε hε =
        mixedMoment μ (Fin.append (fun j => m.reflectTest (F j))
          (fun j => shiftProbe (s • v) (G j))) := by
    rw [← mollifiedMoment_translate hT _ w]
    unfold mollifiedMoment
    rw [← mixedMoment_reindex μ _ e]
    congr 1
    funext j
    refine Fin.addCases (fun p => ?_) (fun q => ?_) j
    · simp only [heL, ite_false, add_zero, Fin.append_left, F, m.reflectTest_reflectTest, b]
    · simp only [heR, ite_true, Fin.append_right, G, shiftProbe_comp, b]
      congr 1
      abel
  obtain ⟨H, hH, _, hreal, hnorm⟩ := hBnd F G hF hG
  exact ⟨H, hH, fun t ht => by rw [hformula t]; exact hreal t ht, hnorm⟩

open Classical in
/-- Small displacements of the right cluster in a strict cut satisfy a Lipschitz estimate
which is local in the configuration and uniform over small mollifier radii. -/
theorem IsProbeTangent.exists_local_mollifiedMoment_cut_bound
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (i : Fin 3) (S : Set (Fin n))
    (a : ℝ) (hleft : ∀ j ∉ S, x j i < a) (hright : ∀ j ∈ S, a < x j i) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (y : Config 2 n), dist y x ≤ η →
      ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ η → ∀ {t : ℝ}, |t| ≤ η →
        |mollifiedMoment μ (fun j => y j + if j ∈ S then t • Pi.single i 1 else 0) ε hε -
          mollifiedMoment μ y ε hε| ≤ C * |t| := by
  obtain ⟨δ, hδ, r, hr, B, hB, h⟩ := ht.exists_local_mollifiedMoment_cut_extension x hx i S a
    hleft hright
  refine ⟨min r (δ / 4), lt_min hr (by positivity), 2 * B / δ, by positivity, ?_⟩
  intro y hy ε hε hεr t ht
  obtain ⟨G, hG, hreal, hnorm⟩ := h y (hy.trans (min_le_left _ _)) hε
    (hεr.trans (min_le_left _ _))
  have hsmall : |t| ≤ δ / 4 := ht.trans (min_le_right _ _)
  have hbound := norm_sub_le_of_bounded_halfPlane hδ hG hnorm hsmall
  have h0 : G 0 = (mollifiedMoment μ y ε hε : ℂ) := by
    simpa only [Complex.ofReal_zero, zero_smul, ite_self, add_zero] using hreal 0 (by linarith)
  rw [hreal t (by linarith [(abs_le.mp hsmall).1]), h0, ← Complex.ofReal_sub] at hbound
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
