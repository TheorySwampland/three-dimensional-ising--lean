module

public import StressTensor.IsingIII.RealTime.Kernel.Letter

/-! A strict margin fixes all heat widths on a neighborhood. There the
point kernel is the vacuum matrix element of a finite product of bounded
operators holomorphic in the complex coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Kernel

open UniqueCFT UniqueCFT.GNS.Spectrum Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {n : ℕ} {z w : ComplexConfig 2 n} {ε δ : ℝ}

variable (A : Fin n → Letter R)

theorem differentiable_factor (he : 0 < ε) (hz : Room z ε) (i : Fin n) :
    DifferentiableAt ℂ (fun w => factor A he w i) z := by
  by_cases hi : i.val+1 < n
  · have hs : DifferentiableAt ℂ (fun w : ComplexConfig 2 n =>
        w ⟨i.val+1,hi⟩ - w i - delay (2*ε)) z := by fun_prop
    simp only [factor, step_eq ε _ i hi]
    have hd := (Tube.differentiableAt_Z R (hz i hi)).comp z hs
    exact (differentiableAt_const ((A i).op he he)).mul hd
  simp only [factor, step_end ε _ i hi]
  exact differentiableAt_const _

theorem differentiable_product {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (B : D → Fin n → Op R) {x : D} (hb : ∀ i, DifferentiableAt ℂ (fun y => B y i) x) :
    DifferentiableAt ℂ (fun y => (List.ofFn (B y)).prod) x := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact differentiableAt_const _
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hb 0).mul (ih (fun y i => B y i.succ) (fun i => hb i.succ))

theorem differentiable_sample (he : 0 < ε) (hz : Room z ε) :
    DifferentiableAt ℂ (sample A he) z := by
  have hd := differentiable_product (factor A he) (differentiable_factor A he hz)
  exact ((innerSL ℂ (GNS.vacuum R)).differentiableAt).comp z
    (hd.clm_apply (differentiableAt_const (GNS.vacuum R)))

theorem local_eq (he : 0 < ε) (hz : Room z ε) :
    value A =ᶠ[𝓝 z] sample A he :=
  (room_nhds hz).mono fun _ hw => value_eq A he hw.fits

theorem differentiableAt_value (hz : z ∈ ordered n) : DifferentiableAt ℂ (value A) z := by
  obtain ⟨ε, he, hr⟩ := exists_room hz
  exact (differentiable_sample A he hr).congr_of_eventuallyEq (local_eq A he hr)

theorem differentiable_value : DifferentiableOn ℂ (value A) (ordered n) :=
  fun _ hz => (differentiableAt_value A hz).differentiableWithinAt

theorem differentiable_forward :
    DifferentiableOn ℂ (value A) (QFTInfra.Foundation.Tube.forwardTube 2 n) :=
  (differentiable_value A).mono (fun _ => ordered_of_forward)

theorem value_congr (hz : z ∈ ordered n) (he : ∀ (i : Fin n) (hi : i.val+1 < n),
    z ⟨i.val+1,hi⟩ - z i = w ⟨i.val+1,hi⟩ - w i) : value A z = value A w := by
  obtain ⟨ε, hε, hr⟩ := exists_room hz
  have hw : Fits w ε := by
    intro i hi
    rw [← he i hi]
    exact hr.fits i hi
  rw [value_eq A hε hr.fits, value_eq A hε hw]
  apply congrArg expectation
  funext i
  have hs : step ε z i = step ε w i := by
    by_cases hi : i.val+1 < n
    · rw [step_eq _ _ _ hi, step_eq _ _ _ hi, he i hi]
    rw [step_end _ _ _ hi, step_end _ _ _ hi]
  rw [factor, factor, hs]

theorem value_translate (hz : z ∈ ordered n) (u : Tube.PointC) :
    value A (fun i => z i + u) = value A z := by
  exact (value_congr A hz (w := fun i => z i + u) (fun i hi => (add_sub_add_right_eq_sub _ _ _).symm)).symm

theorem Fits.displace (hz : Fits z ε) (x : Config 2 n) :
    Fits (fun i => z i + Tube.realPoint (x i)) ε := by
  intro i hi
  rw [add_sub_add_comm, add_sub_right_comm, ← Tube.realPoint_sub]
  exact Tube.closed_add (hz i hi) (Tube.real_closed _)

theorem ordered_displace (hz : z ∈ ordered n) (x : Config 2 n) :
    (fun i => z i + Tube.realPoint (x i)) ∈ ordered n := by
  obtain ⟨ε, he, hr⟩ := exists_room hz
  exact (hr.fits.displace x).ordered he

theorem exists_small_room (hz : z ∈ ordered n) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Room z ε :=
  ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((((eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).mono fun _ h => h.le).and
      (room_small hz)).filter_mono nhdsWithin_le_nhds)).exists

theorem product_bound {B : Fin n → Op R} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ‖B i‖ ≤ K) (x : GNS.space R) :
    ‖(List.ofFn B).prod x‖ ≤ K^n * ‖x‖ := by
  induction n with
  | zero => simp [one_apply_eq_self]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, pow_succ', mul_assoc]
    exact ((B 0).le_of_opNorm_le (hb 0) _).trans
      (mul_le_mul_of_nonneg_left (ih (B := fun i => B i.succ) (fun i => hb i.succ)) hK)

theorem value_bound {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i, (A i).cost ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1) (hz : Fits z ε) :
    ‖value A z‖ ≤ K^n * (ε^(3*n))⁻¹ := by
  have hb (i : Fin n) : ‖factor A he z i‖ ≤ K * (ε^3)⁻¹ := by
    rw [factor]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Tube.opNorm_Z R (hz.step_mem i))).trans
        (((A i).bound he he').trans (mul_le_mul_of_nonneg_right (hA i) (by positivity))))
  rw [value_eq A he hz, sample, expectation]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [vacuum_norm, one_mul]
  refine (product_bound (by positivity) hb (GNS.vacuum R)).trans_eq ?_
  rw [vacuum_norm, mul_one, mul_pow, inv_pow, ← pow_mul]

theorem clearance_bound {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i, (A i).cost ≤ K)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hz : ∀ (i : Fin n) (hi : i.val+1 < n), 2*ε ≤ clearance (z ⟨i.val+1,hi⟩ - z i)) :
    ‖value A z‖ ≤ K^n * (ε^(3*n))⁻¹ :=
  value_bound A hK hA he he' (fits_iff.mpr hz)

/-! ## Independent left and right heat times -/

variable {q : Config 2 n} {s t : Fin n → ℝ}

/-- The leading complex point is free. The intervening imaginary times
are the sums of the two gaps on opposite sides of each separating plane. -/
def Gaps (q : Config 2 n) (s t : Fin n → ℝ) (z : ComplexConfig 2 n) : Prop :=
  ∀ (i : Fin n) (hi : i.val+1 < n),
    z ⟨i.val+1,hi⟩ - z i = Tube.realPoint (q ⟨i.val+1,hi⟩ - q i) +
      delay (t i + s ⟨i.val+1,hi⟩)

theorem Gaps.ordered (hg : Gaps q s t z) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) :
    z ∈ ordered n := by
  intro i hi
  rw [hg i hi, add_comm (Tube.realPoint _) (delay _)]
  exact Tube.region_add (delay_region (add_pos (ht i) (hs _))) (Tube.real_closed _)

theorem Gaps.step_eqn (hg : Gaps q s t z) (ε : ℝ) (i : Fin n) (hi : i.val+1 < n) :
    step ε z i = delay (t i-ε) + (Tube.realPoint (q ⟨i.val+1,hi⟩ - q i) +
      delay (s ⟨i.val+1,hi⟩ - ε)) := by
  rw [step_eq _ _ _ hi, hg i hi, delay_add, delay_twice, delay_sub, delay_sub]
  abel

theorem Gaps.fits (hg : Gaps q s t z) (hs : ∀ i, ε ≤ s i) (ht : ∀ i, ε ≤ t i) :
    Fits z ε := by
  intro i hi
  rw [← step_eq _ _ _ hi, hg.step_eqn ε i hi]
  exact Tube.closed_add (delay_closed (sub_nonneg.mpr (ht i)))
    (Tube.closed_add (Tube.real_closed _) (delay_closed (sub_nonneg.mpr (hs _))))

theorem Gaps.between (R : WightmanFamily 2) (hg : Gaps q s t z)
    (hs : ∀ i, ε ≤ s i) (ht : ∀ i, ε ≤ t i) (i : Fin n) (hi : i.val+1 < n)
    (x : GNS.space R) :
    Tube.Z R (step ε z i) x =
      (timeHeat R).T (t i-ε) (GNS.translation R (-(q i))
        (GNS.translation R (q ⟨i.val+1,hi⟩) ((timeHeat R).T (s ⟨i.val+1,hi⟩-ε) x))) := by
  have hl := sub_nonneg.mpr (ht i)
  have hr := sub_nonneg.mpr (hs ⟨i.val+1,hi⟩)
  have ht' {v : ℝ} (hv : 0 ≤ v) (y : GNS.space R) :
      Tube.Z R (delay v) y = (timeHeat R).T v y := Tube.Z_heat R hv y
  have hq (y : GNS.space R) :
      GNS.translation R (q ⟨i.val+1,hi⟩ - q i) y =
      GNS.translation R (-(q i)) (GNS.translation R (q ⟨i.val+1,hi⟩) y) := by
    rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add, sub_eq_add_neg,
      add_comm (q ⟨i.val+1,hi⟩) (-(q i))]
  rw [hg.step_eqn ε i hi, Tube.Z_add R (delay_closed hl)
      (Tube.closed_add (Tube.real_closed _) (delay_closed hr)),
    Tube.Z_add R (Tube.real_closed _) (delay_closed hr), Tube.Z_real, ht' hl, ht' hr, hq]

theorem exists_common (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, ε ≤ s i) ∧ ∀ i, ε ≤ t i := by
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, u ≤ s i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (hs i)).mono fun _ h => h.le
  have h₂ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i, u ≤ t i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (ht i)).mono fun _ h => h.le
  exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists

/-- Real spacetime translate of a single double-gap matrix. -/
def translated (A : Letter R) (q : Point 2) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Op R :=
  GNS.translation R q * A.op hs ht * GNS.translation R (-q)

theorem value_translated (q : Config 2 n) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hg : Gaps q s t z) :
    value A z = expectation (fun i => translated (A i) (q i) (hs i) (ht i)) := by
  obtain ⟨ε, he, hl, hr⟩ := exists_common hs ht
  rw [value_eq A he (hg.fits hl hr), sample]
  symm
  refine compare_expectation _ _ (fun i x =>
    GNS.translation R (q i) ((timeHeat R).T (s i-ε) x)) ?_ ?_ ?_
  · intro i hi x
    simp only [translated, factor, mul_apply_eq_comp,
      (A i).shorten (hs i) (ht i) he he (hl i) (hr i), hg.between R hl hr i hi]
  · intro i hi
    simp only [translated, factor, mul_apply_eq_comp, GNS.translation_vacuum, step_end _ _ _ hi,
      Tube.Z_zero, (A i).shorten (hs i) (ht i) he he (hl i) (hr i),
      heat_vacuum R Diamond.time time_future (sub_nonneg.mpr (hr i))]
  intro i x
  rw [translation_bra, heat_bra R (sub_nonneg.mpr (hl i))]

theorem value_real (q : Config 2 n) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hg : Gaps q s t z) :
    value A z = ⟪GNS.vacuum R, (List.ofFn (fun i =>
      GNS.translation R (q i) * (A i).op (hs i) (ht i) * GNS.translation R (-(q i)))).prod
        (GNS.vacuum R)⟫_ℂ :=
  value_translated A q hs ht hg

end StressTensor.IsingIII.RealTime.Kernel
end
