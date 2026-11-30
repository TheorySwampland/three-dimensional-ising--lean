module

public import NonzeroQFT.AngularOrdering
public import NonzeroQFT.TwoPointTubeGeometry

/-!
# Uniform clearance for the angular endpoint clusters

A fixed ordered split remains valid on a closed real interval around its base
angle. The clearance also controls the two endpoint clusters after their real
outer links are absorbed.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set
open scoped Topology

/-- A quantitative version of positive ordered time coordinates for a cluster. -/
def AngularClusterMargin {k : ℕ} (i : Fin 3) (γ : ℝ) (Y : Config 2 k) : Prop :=
  (∀ a, γ ≤ Y a i) ∧ (∀ a b, a < b → γ ≤ Y b i - Y a i)

theorem AngularClusterMargin.strictMono {k : ℕ} {i : Fin 3} {γ : ℝ}
    {Y : Config 2 k} (h : AngularClusterMargin i γ Y) (hγ : 0 < γ) :
    StrictMono (fun a => Y a i) :=
  fun a b hab => sub_pos.mp (hγ.trans_le (h.2 a b hab))

/-- The ordered coordinate lower bound controls distance in physical space. -/
theorem AngularClusterMargin.le_dist {k : ℕ} {i : Fin 3} {γ : ℝ}
    {Y : Config 2 k} (h : AngularClusterMargin i γ Y) {a b : Fin k} (hab : a ≠ b) :
    γ ≤ dist (Y a) (Y b) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · rw [dist_comm]
    exact (h.2 a b hab).trans (le_trans (le_abs_self _)
      (by simpa only [Real.dist_eq] using dist_le_pi_dist (Y b) (Y a) i))
  · exact (h.2 b a hba).trans (le_trans (le_abs_self _)
      (by simpa only [Real.dist_eq] using dist_le_pi_dist (Y a) (Y b) i))

theorem AngularClusterMargin.add_const {k : ℕ} {i : Fin 3} {γ : ℝ}
    {Y : Config 2 k} (h : AngularClusterMargin i γ Y) {v : Point 2} (hv : 0 ≤ v i) :
    AngularClusterMargin i γ (fun a => Y a + v) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · simpa only [Pi.add_apply] using (h.1 a).trans (le_add_of_nonneg_right hv)
  · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h.2 a b hab

namespace AngularOrderedSplit

/-- The real left endpoint uses the opposite angle in its reflected coordinates. -/
def leftAt {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α : ℝ) : Config 2 k :=
  fun a => (planeRotation i j (-α)).mulVec (D.left a)

/-- The real right endpoint keeps the original angle. -/
def rightAt {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α : ℝ) : Config 2 k :=
  fun a => (planeRotation i j α).mulVec (D.right a)

/-- Rotate all three links along with the cuts. -/
def linkAt {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α : ℝ) : Config 2 3 :=
  fun a => (planeRotation i j α).mulVec (D.link a)

/-- Folding the real first link into the left vector reverses the transverse shift.
The time displacement of this reflected shift retains its sign. -/
def linkedLeft {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) : Config 2 k :=
  fun a => D.leftAt i j α a +
    -(coordinateFieldMirror i).reflect (D.linkAt i j α 0 - (t / 2) • Pi.single i 1)

/-- Folding the real last link into the right vector uses its usual displacement. -/
def linkedRight {k : ℕ} (D : AngularOrderedSplit k) (i j : Fin 3) (α t : ℝ) : Config 2 k :=
  fun a => D.rightAt i j α a + (D.linkAt i j α 2 - (t / 2) • Pi.single i 1)

end AngularOrderedSplit

private theorem continuous_planeRotation_time {i j : Fin 3} (hij : i ≠ j) (x : Point 2) :
    Continuous (fun α => (planeRotation i j α).mulVec x i) := by
  simp only [planeRotation, coordinatePlaneRotation_mulVec_left hij]
  fun_prop

private theorem eventually_le_of_pos {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), z.2 ≤ f z.1 := by
  have hU : IsOpen {z : ℝ × ℝ | z.2 < f z.1} :=
    isOpen_lt continuous_snd (hf.comp continuous_fst)
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), z.2 < f z.1 := hU.mem_nhds h0
  exact he.mono fun z hz => le_of_lt hz

private theorem eventually_angularClusterMargin {k : ℕ} {i : Fin 3}
    {Y : ℝ → Config 2 k} (hcont : ∀ a, Continuous (fun α => Y α a i))
    (hpos : ∀ a, 0 < Y 0 a i) (horder : StrictMono (fun a => Y 0 a i)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), AngularClusterMargin i z.2 (Y z.1) := by
  have htime : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ a, z.2 ≤ Y z.1 a i :=
    eventually_all.mpr fun a => eventually_le_of_pos (hcont a) (hpos a)
  have hgap : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ a b, a < b → z.2 ≤ Y z.1 b i - Y z.1 a i := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a < b
    · exact (eventually_le_of_pos ((hcont b).sub (hcont a)) (sub_pos.mpr (horder hab))).mono
        fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h => False.elim (hab h)
  exact htime.and hgap

/-- The link margins and both positive endpoint clusters have a common clearance
on a compact real angular interval. Absorbing either outer link, including the
half-delay, preserves the same clearance whenever `t ≤ γ`. -/
theorem exists_angularOrderedSplit_margin {k : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {x : Config 2 (2 * k + 2)} (hx : StrictMono (fun a => x a i)) :
    let D := angularOrderedSplit i x
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧ ∀ α ∈ Icc (-r) r,
      (∀ a, γ ≤ D.linkAt i j α a i) ∧
      AngularClusterMargin i γ (D.leftAt i j α) ∧
      AngularClusterMargin i γ (D.rightAt i j α) ∧
      ∀ t ≤ γ, AngularClusterMargin i γ (D.linkedLeft i j α t) ∧
        AngularClusterMargin i γ (D.linkedRight i j α t) := by
  dsimp only
  let D := angularOrderedSplit i x
  obtain ⟨hLpos, hLorder, hRpos, hRorder⟩ := angularOrderedSplit_endpoint_pos hx
  have hlink : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ a, z.2 ≤ D.linkAt i j z.1 a i :=
    eventually_all.mpr fun a => eventually_le_of_pos
      (continuous_planeRotation_time hij (D.link a))
      (by simpa only [AngularOrderedSplit.linkAt, planeRotation_zero hij, Matrix.one_mulVec]
          using angularOrderedSplit_link_pos hx a)
  have hleft : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      AngularClusterMargin i z.2 (D.leftAt i j z.1) :=
    eventually_angularClusterMargin
      (fun a => (continuous_planeRotation_time hij (D.left a)).comp continuous_neg)
      (by simpa only [AngularOrderedSplit.leftAt, neg_zero, planeRotation_zero hij, Matrix.one_mulVec]
          using hLpos)
      (by simpa only [AngularOrderedSplit.leftAt, neg_zero, planeRotation_zero hij, Matrix.one_mulVec]
          using hLorder)
  have hright : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      AngularClusterMargin i z.2 (D.rightAt i j z.1) :=
    eventually_angularClusterMargin
      (fun a => continuous_planeRotation_time hij (D.right a))
      (by simpa only [AngularOrderedSplit.rightAt, planeRotation_zero hij, Matrix.one_mulVec]
          using hRpos)
      (by simpa only [AngularOrderedSplit.rightAt, planeRotation_zero hij, Matrix.one_mulVec]
          using hRorder)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlink.and (hleft.and hright))
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  refine ⟨r, r, hr, hr, fun α hα => ?_⟩
  have hαball : (α, r) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hr]
    exact max_lt ((abs_le.mpr hα).trans_lt (half_lt_self hδ)) (half_lt_self hδ)
  obtain ⟨hl, hL, hR⟩ := hball hαball
  refine ⟨hl, hL, hR, fun t ht => ⟨hL.add_const ?_, hR.add_const ?_⟩⟩
  · simp only [Pi.neg_apply, coordinateFieldMirror_reflect_apply, ite_true, neg_neg,
      Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith only [hl 0, hr, ht]
  · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith only [hl 2, hr, ht]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
