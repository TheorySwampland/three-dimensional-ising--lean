module

public import StressTensor.IsingIII.RealTime.Kernel.Analytic
public import StressTensor.IsingIII.RealTime.Chain.Wick
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Actual

/-! Finite mixed point kernels on the magnetic reconstruction, including
the real-time orbit at positive gaps and the Wick slice for arbitrary
ordered Euclidean configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Kernel

open UniqueCFT UniqueCFT.GNS.Spectrum Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {n : ℕ} {z w : ComplexConfig 2 n} {ε δ : ℝ}

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot foot_join join_shift)
open QFTInfra.WickRotationReconstruction (wickRotate)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν ζ μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}
    {k m : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

variable (D : Source h p ha) (M : Unit.Model μ R p)

/-! ## The two actual insertions on the magnetic reconstruction -/

/-- Phase-corrected stress insertion. -/
def stress (i j : Fin 3) : Letter R where
  op := fun hs ht => D.gap M 0 i j hs ht
  shorten := by
    intro s t u v hs ht hu hv hus hvt x
    apply ext_inner_left ℂ
    intro y
    rw [← heat_inner R (sub_nonneg.mpr hus)]
    exact D.gap_shorten M 0 i j hs ht hu hv hus hvt y x
  cost := D.cost
  nonneg := D.cost_pos.le
  bound := by
    intro s hs _
    simpa only [min_self] using D.gap_bound M 0 i j hs hs

/-- The original magnetic insertion, with its single inverse power
estimated by the same cubic power as the stress insertion. -/
def magnetic (h : IsMagneticCFTLimit ν ζ μ R Δ) (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p) : Letter R where
  op := fun hs ht => Chain.magnetic h ha M 0 hs ht
  shorten := by
    intro s t u v hs ht hu hv hus hvt x
    apply ext_inner_left ℂ
    intro y
    rw [← heat_inner R (sub_nonneg.mpr hus)]
    exact Chain.magnetic_shorten h ha M 0 hs ht hu hv hus hvt y x
  cost := Chain.magneticCost h p
  nonneg := (Chain.magneticCost_pos h p).le
  bound := by
    intro s hs hs'
    exact (Chain.magnetic_small h ha M 0 hs hs').trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hs 3)
        (pow_le_of_le_one hs.le hs' (by decide))) (Chain.magneticCost_pos h p).le)

variable (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)

/-- A double-gap insertion at a specified real spatial location, with
the species and tensor indices determined before ordering the points. -/
def slot (v : Fin k ⊕ Fin m) (y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Op R :=
  match v with
  | .inl b => D.gap M y (i b) (j b) hs ht
  | .inr _ => Chain.magnetic h ha M y hs ht

def family (l : Fin n) : Letter R :=
  match e l with
  | .inl b => stress D M (i b) (j b)
  | .inr _ => magnetic h ha M

theorem family_op (l : Fin n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (family D M i j e l).op hs ht = slot D M i j (e l) 0 hs ht := by
  unfold family
  cases e l <;> rfl

theorem family_cost (l : Fin n) :
    (family D M i j e l).cost ≤ max D.cost (Chain.magneticCost h p) := by
  unfold family
  cases e l
  · exact le_max_left _ _
  exact le_max_right _ _

/-- Mixed complex point kernel in absolute coordinates. -/
def mixed (z : ComplexConfig 2 n) := value (family D M i j e) z

theorem mixed_prod (he : 0 < ε) (hz : Fits z ε) :
    mixed D M i j e z = ⟪GNS.vacuum R, (List.ofFn fun l =>
      slot D M i j (e l) 0 he he * Tube.Z R (step ε z l)).prod (GNS.vacuum R)⟫_ℂ := by
  rw [mixed, value_prod _ he hz]
  simp only [family_op]

theorem differentiable_mixed : DifferentiableOn ℂ (mixed D M i j e) (ordered n) :=
  differentiable_value (family D M i j e)

theorem mixed_forward :
    DifferentiableOn ℂ (mixed D M i j e) (QFTInfra.Foundation.Tube.forwardTube 2 n) :=
  differentiable_forward (family D M i j e)

theorem mixed_translate (hz : z ∈ ordered n) (u : Tube.PointC) :
    mixed D M i j e (fun l => z l + u) = mixed D M i j e z :=
  value_translate (family D M i j e) hz u

theorem mixed_bound (he : 0 < ε) (he' : ε ≤ 1) (hz : Fits z ε) :
    ‖mixed D M i j e z‖ ≤ (max D.cost (Chain.magneticCost h p))^n * (ε^(3*n))⁻¹ :=
  value_bound (family D M i j e) (D.cost_pos.le.trans (le_max_left _ _))
    (family_cost D M i j e) he he' hz

theorem mixed_clearance_bound (he : 0 < ε) (he' : ε ≤ 1)
    (hz : ∀ (l : Fin n) (hl : l.val+1 < n), 2*ε ≤ clearance (z ⟨l.val+1,hl⟩ - z l)) :
    ‖mixed D M i j e z‖ ≤ (max D.cost (Chain.magneticCost h p))^n * (ε^(3*n))⁻¹ :=
  mixed_bound D M i j e he he' (fits_iff.mpr hz)

/-- A neighborhood and a common bound independent of every real
spacetime coordinate of the smearing variables. -/
theorem mixed_local_bound (hz : z ∈ ordered n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, ∀ x : Config 2 n,
      ‖mixed D M i j e (fun l => w l + Tube.realPoint (x l))‖ ≤ B := by
  obtain ⟨ε, he, he', hr⟩ := exists_small_room hz
  have hK := D.cost_pos.trans_le (le_max_left D.cost (Chain.magneticCost h p))
  refine ⟨(max D.cost (Chain.magneticCost h p))^n * (ε^(3*n))⁻¹, by positivity, ?_⟩
  exact (room_nhds hr).mono fun _ hw x => mixed_bound D M i j e he he' (hw.fits.displace x)

theorem slot_space (v : Fin k ⊕ Fin m) (y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ : GNS.space R) :
    GNS.translation R (join 0 y) (slot D M i j v 0 hs ht ξ) =
      slot D M i j v y hs ht (GNS.translation R (join 0 y) ξ) := by
  cases v with
  | inl b => simpa only [slot, zero_add] using D.gap_space M (i b) (j b) y 0 hs ht ξ
  | inr b => simpa only [slot, zero_add] using Chain.magnetic_space h ha M y 0 hs ht ξ

theorem cancel_space (R : WightmanFamily 2) (q : Point 2) (x : GNS.space R) :
    GNS.translation R (join 0 (foot q)) (GNS.translation R (-q) x) =
      (evolution R).U (-(q 0)) x := by
  have he : join 0 (foot q) + -q = (-(q 0)) • Diamond.time := by
    rw [← join_shift, zero_sub]
    abel
  rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add, he, evolution, GNS.timeGroup_apply]

theorem translated_slot (l : Fin n) (q : Point 2) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    translated (family D M i j e l) q hs ht =
      (evolution R).U (q 0) * slot D M i j (e l) (foot q) hs ht * (evolution R).U (-(q 0)) := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [translated, mul_apply_eq_comp, family_op]
  rw [PointMatrix.split_translation R q, slot_space, cancel_space]

theorem mixed_real (q : Config 2 n) {s t : Fin n → ℝ}
    (hs : ∀ l, 0 < s l) (ht : ∀ l, 0 < t l) (hg : Gaps q s t z) :
    mixed D M i j e z = ⟪GNS.vacuum R, (List.ofFn fun l =>
      (evolution R).U (q l 0) * slot D M i j (e l) (foot (q l)) (hs l) (ht l) *
        (evolution R).U (-(q l 0))).prod (GNS.vacuum R)⟫_ℂ := by
  rw [mixed, value_translated _ q hs ht hg, expectation]
  simp only [translated_slot]

/-! ## The entire strictly ordered Euclidean slice -/

theorem wick_ordered (q : Config 2 n) (ht : StrictMono fun l => q l 0) :
    wickRotate q ∈ ordered n := by
  intro l hl
  rw [Tube.wickRotate_eq, Tube.wickRotate_eq, ← Tube.wickPoint_sub]
  exact Tube.wickPoint_region (sub_pos.mpr (ht (show l < ⟨l.val+1,hl⟩ from Nat.lt_succ_self _)))

theorem wick_gaps (q : Config 2 n) (b : Fin (n+1) → ℝ) :
    Gaps (fun l => join 0 (foot (q l)))
      (fun l => q l 0 - b l.castSucc) (fun l => b l.succ - q l 0) (wickRotate q) := by
  intro l hl
  have he : b l.succ - q l 0 + (q ⟨l.val+1,hl⟩ 0 - b (⟨l.val+1,hl⟩ : Fin n).castSucc) =
      q ⟨l.val+1,hl⟩ 0 - q l 0 := by
    rw [show (⟨l.val+1,hl⟩ : Fin n).castSucc = l.succ from rfl]
    abel
  rw [he, Tube.wickRotate_eq, Tube.wickRotate_eq, Tube.wickPoint_split, Tube.wickPoint_split,
    Tube.realPoint_sub, delay_sub]
  unfold delay
  abel

theorem slot_wick (v : Fin k ⊕ Fin m) (q : Point 2) {l r : ℝ}
    (hl : l < q 0) (hr : q 0 < r) :
    slot D M i j v (foot q) (sub_pos.mpr hl) (sub_pos.mpr hr) =
      Chain.wickLetter M D i j v q hl hr := by
  cases v <;> rfl

/-- Every family of cuts, including arbitrary exterior cuts, gives this
same value on the Euclidean slice. No positivity of the first time is required. -/
theorem mixed_wick (x : Config 2 k) (y : Config 2 m) (b : Fin (n+1) → ℝ)
    (hb : Chain.Between (Sum.elim x y) e b) :
    mixed D M i j e (wickRotate (fun l => Sum.elim x y (e l))) =
      ⟪GNS.vacuum R, Chain.wick M D x y i j e b hb (GNS.vacuum R)⟫_ℂ := by
  have hw := mixed_real D M i j e _
    (s := fun l => Sum.elim x y (e l) 0 - b l.castSucc)
    (t := fun l => b l.succ - Sum.elim x y (e l) 0)
    (fun l => sub_pos.mpr (hb l).1) (fun l => sub_pos.mpr (hb l).2)
    (wick_gaps (fun l => Sum.elim x y (e l)) b)
  simpa only [foot_join, join_zero, neg_zero, (evolution R).zero, one_mul, mul_one, Chain.wick,
    ← slot_wick] using hw

theorem mixed_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (ht : StrictMono fun l => Sum.elim x y (e l) 0) :
    mixed D M i j e (wickRotate (fun l => Sum.elim x y (e l))) =
      (∏ v, phase (i v) (j v)) * (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ) := by
  obtain ⟨b, hb⟩ := Chain.exists_cuts (q := Sum.elim x y) (e := e) ht
  rw [mixed_wick D M i j e x y b hb, Chain.wick_kernel M D hℓ hT]

theorem mixed_back (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (ht : StrictMono fun l => Sum.elim x y (e l) 0) :
    (∏ v, phase (i v) (j v))⁻¹ * mixed D M i j e (wickRotate (fun l => Sum.elim x y (e l))) =
      (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ) := by
  obtain ⟨b, hb⟩ := Chain.exists_cuts (q := Sum.elim x y) (e := e) ht
  rw [mixed_wick D M i j e x y b hb, Chain.wick_back M D hℓ hT]

/-- A simultaneous choice on the original space, before specifying any
positive lattice calibration or stress tensor witness. -/
def actual (h : IsMagneticCFTLimit ν ζ μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) : ComplexConfig 2 n → ℂ :=
  mixed (source h p ha) (Unit.model h p) i j e

theorem actual_spec (h : IsMagneticCFTLimit ν ζ μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k m n : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m),
      DifferentiableOn ℂ (actual h p ha i j e) (ordered n) ∧
      (∀ {z : ComplexConfig 2 n} {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (∀ (l : Fin n) (hl : l.val+1 < n), 2*ε ≤ clearance (z ⟨l.val+1,hl⟩ - z l)) →
        ‖actual h p ha i j e z‖ ≤ K^n * (ε^(3*n))⁻¹) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, 0 < ℓ.1 ∧ 0 < ℓ.2 →
        IsStressEnergyTensor ν ζ μ Δ ℓ T C → ∀ (x : Config 2 k) (y : Config 2 m),
        (StrictMono fun l => Sum.elim x y (e l) 0) →
        (∏ v, phase (i v) (j v))⁻¹ * actual h p ha i j e (wickRotate (fun l => Sum.elim x y (e l))) =
          (T.kernel k m x y (fun v => component (i v) (j v)) : ℂ) := by
  let D := source h p ha
  let M := Unit.model h p
  refine ⟨max D.cost (Chain.magneticCost h p), D.cost_pos.trans_le (le_max_left _ _), ?_⟩
  intro k m n i j e
  refine ⟨differentiable_mixed D M i j e, ?_, ?_⟩
  · intro z ε he he' hz
    exact mixed_clearance_bound D M i j e he he' hz
  intro ℓ T C hℓ hT x y ht
  exact mixed_back D M i j e hℓ hT x y ht


end StressTensor.IsingIII.RealTime.Kernel
end
