module

public import IsingI.PositiveCurrent.Identity
import IsingI.PositiveCurrent.Independent
import IsingI.PositiveCurrent.Zero

/-! The two-replica expansion on a finite labelled graph. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private def agreement (D : Finset V) (σ τ : V → Bool) : Finset V :=
  D.filter fun v => σ v = τ v

/-- With one replica fixed, the set of matching spins in a domain is uniform
on its powerset. The spins outside the domain are still summed over. -/
private theorem agreement_avg (D : Finset V) (σ : V → Bool) (F : Finset V → ℝ) :
    ∑ S ∈ D.powerset, F S = 2 ^ D.card * spinAvg (fun τ => F (agreement D σ τ)) := by
  induction D using Finset.induction_on generalizing F with
  | empty =>
    simp [spinAvg, agreement, Fintype.card_bool]
  | @insert v D hv ih =>
    let flip : (V → Bool) → (V → Bool) := fun τ => Function.update τ v (!τ v)
    have inv : Function.Involutive flip := by
      intro τ
      simp [flip]
    have hpt : ∀ τ, F (agreement D σ τ) + F (insert v (agreement D σ τ)) =
        F (agreement (insert v D) σ τ) + F (agreement (insert v D) σ (flip τ)) := by
      intro τ
      have hu : agreement D σ (flip τ) = agreement D σ τ := by
        apply Finset.filter_congr
        intro w hw
        have hwv : w ≠ v := fun e => hv (e ▸ hw)
        simp [flip, Function.update_of_ne hwv]
      have hins (ρ : V → Bool) : agreement (insert v D) σ ρ =
          if σ v = ρ v then insert v (agreement D σ ρ) else agreement D σ ρ :=
        Finset.filter_insert _ _ _
      rw [hins, hins, hu, show flip τ v = !τ v by simp [flip]]
      cases σ v <;> cases τ v <;> simp [add_comm]
    have hsum := Equiv.sum_comp (inv.toPerm flip) (fun τ => F (agreement (insert v D) σ τ))
    change (∑ τ, F (agreement (insert v D) σ (flip τ))) = _ at hsum
    rw [Finset.sum_powerset_insert hv, ih F, ih (fun S => F (insert v S)), ← mul_add,
      Finset.card_insert_of_notMem hv, pow_succ, mul_assoc]
    simp only [spinAvg, ← add_div, ← Finset.sum_add_distrib, hpt]
    rw [Finset.sum_add_distrib, hsum]
    ring

omit [Fintype V] in
private theorem disagreement (D : Finset V) (σ τ : V → Bool) :
    D \ agreement D σ τ = D.filter fun v => σ v ≠ τ v := by
  ext v
  simp [agreement]
  tauto

private theorem sgn_ne {b c : Bool} (h : b ≠ c) : DSS.sgn c = - DSS.sgn b := by
  cases b <;> cases c <;> simp_all [DSS.sgn]

omit [Fintype V] [DecidableEq V] in
private theorem agreement_Y (D : Finset V) (f : V → ℝ) (σ τ : V → Bool) :
    fieldY (agreement D σ τ) f σ = (fieldY D f σ + fieldY D f τ) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [fieldY, agreement, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : σ v = τ v
  · rw [ite_eq_left hv, hv]; ring
  · rw [ite_eq_right hv, sgn_ne hv]; ring

omit [Fintype V] in
private theorem disagreement_Y (D : Finset V) (f : V → ℝ) (σ τ : V → Bool) :
    fieldY (D \ agreement D σ τ) f σ = (fieldY D f σ - fieldY D f τ) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), disagreement]
  simp only [fieldY, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : σ v = τ v
  · rw [ite_eq_right (not_not.mpr hv), hv]; ring
  · rw [ite_eq_left hv, sgn_ne hv]; ring

variable (g : Graph V E)

omit [Fintype V] in
private theorem double_edge (D : Finset V) (σ τ : V → Bool) :
    (∑ e ∈ g.edges (agreement D σ τ), 2 * g.coupling e * DSS.sgn (σ (g.left e)) *
        DSS.sgn (σ (g.right e))) +
      (∑ e ∈ g.edges (D \ agreement D σ τ), 2 * g.coupling e * DSS.sgn (σ (g.left e)) *
        DSS.sgn (σ (g.right e))) =
    (∑ e ∈ g.edges D, g.coupling e * DSS.sgn (σ (g.left e)) * DSS.sgn (σ (g.right e))) +
      (∑ e ∈ g.edges D, g.coupling e * DSS.sgn (τ (g.left e)) * DSS.sgn (τ (g.right e))) := by
  have hA : g.edges (agreement D σ τ) = (g.edges D).filter fun e =>
      σ (g.left e) = τ (g.left e) ∧ σ (g.right e) = τ (g.right e) := by
    ext e
    simp only [edges, agreement, Finset.mem_filter]
    tauto
  have hB : g.edges (D \ agreement D σ τ) = (g.edges D).filter fun e =>
      σ (g.left e) ≠ τ (g.left e) ∧ σ (g.right e) ≠ τ (g.right e) := by
    rw [disagreement]
    ext e
    simp only [edges, Finset.mem_filter]
    tauto
  rw [hA, hB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hl : σ (g.left e) = τ (g.left e) <;>
    by_cases hr : σ (g.right e) = τ (g.right e)
  · simp [hl, hr]; ring
  · simp [hl, hr, sgn_ne hr]
  · simp [hl, hr, sgn_ne hl]
  · simp [hl, hr, sgn_ne hl, sgn_ne hr]; ring

omit [Fintype V] in
private theorem double_weight (D : Finset V) (f : V → ℝ) (h : ℝ) (σ τ : V → Bool) :
    g.fieldWeight (agreement D σ τ) f 2 (2*h) σ *
      g.fieldWeight (D \ agreement D σ τ) f 2 0 σ =
    g.fieldWeight D f 1 h σ * g.fieldWeight D f 1 h τ := by
  simp only [fieldWeight, ← Real.exp_add, one_mul, zero_mul, add_zero, agreement_Y]
  congr 1
  linarith only [double_edge g D σ τ]

private def twoAvg (w : (V → Bool) → ℝ) (K : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  spinAvg fun σ => spinAvg fun τ => w σ * w τ * K σ τ

section Average
variable (w : (V → Bool) → ℝ) (K L : (V → Bool) → (V → Bool) → ℝ)

private theorem spinAvg_mul_left (c : ℝ) (H : (V → Bool) → ℝ) :
    spinAvg (fun σ => c * H σ) = c * spinAvg H := by
  rw [spinAvg, spinAvg, ← Finset.mul_sum, mul_div_assoc]

private theorem spinAvg_mul_right (c : ℝ) (H : (V → Bool) → ℝ) :
    spinAvg (fun σ => H σ * c) = spinAvg H * c := by
  rw [spinAvg, spinAvg, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem spinAvg_sum {ι : Type} (S : Finset ι) (F : ι → (V → Bool) → ℝ) :
    spinAvg (fun σ => ∑ i ∈ S, F i σ) = ∑ i ∈ S, spinAvg (F i) := by
  simp only [spinAvg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem twoAvg_add :
    twoAvg w (fun σ τ => K σ τ + L σ τ) = twoAvg w K + twoAvg w L := by
  simp only [twoAvg, spinAvg, mul_add, Finset.sum_add_distrib, add_div]

private theorem twoAvg_sub :
    twoAvg w (fun σ τ => K σ τ - L σ τ) = twoAvg w K - twoAvg w L := by
  simp only [twoAvg, spinAvg, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem twoAvg_scale (c : ℝ) :
    twoAvg w (fun σ τ => c * K σ τ) = c * twoAvg w K := by
  have e (σ τ) : w σ * w τ * (c * K σ τ) = c * (w σ * w τ * K σ τ) := mul_left_comm _ _ _
  simp only [twoAvg, e, spinAvg_mul_left]

private theorem twoAvg_prod (A B : (V → Bool) → ℝ) :
    twoAvg w (fun σ τ => A σ * B τ) = spinAvg (fun σ => w σ * A σ) *
      spinAvg (fun τ => w τ * B τ) := by
  have e (σ τ) : w σ * w τ * (A σ * B τ) = (w σ * A σ) * (w τ * B τ) := mul_mul_mul_comm _ _ _ _
  simp only [twoAvg, e, spinAvg_mul_left, spinAvg_mul_right]

private theorem twoAvg_left (A : (V → Bool) → ℝ) :
    twoAvg w (fun σ _ => A σ) = spinAvg (fun σ => w σ * A σ) * spinAvg w := by
  simpa only [mul_one] using twoAvg_prod w A (fun _ => 1)

private theorem twoAvg_right (B : (V → Bool) → ℝ) :
    twoAvg w (fun _ τ => B τ) = spinAvg w * spinAvg (fun τ => w τ * B τ) := by
  simpa only [mul_one, one_mul] using twoAvg_prod w (fun _ => 1) B

end Average

omit [Fintype V] [DecidableEq V] in
private theorem fieldY_local (S : Finset V) (f : V → ℝ) (σ τ : V → Bool)
    (e : ∀ v ∈ S, σ v = τ v) : fieldY S f σ = fieldY S f τ := by
  exact Finset.sum_congr rfl fun v hv => by rw [e v hv]

omit [Fintype V] in
private theorem fieldWeight_local (S : Finset V) (f : V → ℝ) (t h : ℝ)
    (σ τ : V → Bool) (e : ∀ v ∈ S, σ v = τ v) :
    g.fieldWeight S f t h σ = g.fieldWeight S f t h τ := by
  rw [fieldWeight, fieldWeight, fieldY_local S f σ τ e]
  congr 2
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [e _ (g.mem_edges.mp ha).1, e _ (g.mem_edges.mp ha).2]

/-- Apply the replica change of variables to any two local observables.
The agreement set selects the domain carrying the doubled field. -/
private theorem conv_double (D : Finset V) (f : V → ℝ) (h : ℝ)
    (F G : Finset V → (V → Bool) → ℝ) (K : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ S σ τ, (∀ v ∈ S, σ v = τ v) → F S σ = F S τ)
    (hG : ∀ T σ τ, (∀ v ∈ T, σ v = τ v) → G T σ = G T τ)
    (hk : ∀ σ τ, F (agreement D σ τ) σ * G (D \ agreement D σ τ) σ = K σ τ) :
    conv (fun S => spinAvg fun σ => g.fieldWeight S f 2 (2*h) σ * F S σ)
      (fun T => spinAvg fun σ => g.fieldWeight T f 2 0 σ * G T σ) D =
      2 ^ D.card * twoAvg (g.fieldWeight D f 1 h) K := by
  let U := fun (S : Finset V) (σ : V → Bool) =>
    g.fieldWeight S f 2 (2*h) σ * F S σ
  let W := fun (T : Finset V) (σ : V → Bool) =>
    g.fieldWeight T f 2 0 σ * G T σ
  calc
    _ = ∑ S ∈ D.powerset, spinAvg (fun σ => U S σ * W (D \ S) σ) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      symm
      apply spinAvg_mul_of_disjoint (S := S) (T := D \ S) Finset.disjoint_sdiff
      · intro σ τ e
        exact congrArg₂ (· * ·) (g.fieldWeight_local S f 2 (2*h) σ τ e) (hF S σ τ e)
      · intro σ τ e
        exact congrArg₂ (· * ·) (g.fieldWeight_local _ f 2 0 σ τ e) (hG _ σ τ e)
    _ = spinAvg (fun σ => ∑ S ∈ D.powerset, U S σ * W (D \ S) σ) := by
      rw [spinAvg_sum]
    _ = _ := by
      rw [twoAvg, ← spinAvg_mul_left]
      congr 1
      funext σ
      rw [agreement_avg D σ]
      congr 2
      funext τ
      dsimp only [U, W]
      rw [mul_mul_mul_comm, hk, double_weight]

private theorem conv_moment (D : Finset V) (f : V → ℝ) (h : ℝ) (n m : ℕ) :
    conv (g.repMoment f h n) (g.repMoment f 0 m) D =
      2 ^ D.card * twoAvg (g.fieldWeight D f 1 h) (fun σ τ =>
        ((fieldY D f σ + fieldY D f τ) / 2) ^ n *
        ((fieldY D f σ - fieldY D f τ) / 2) ^ m) := by
  unfold repMoment
  simp only [mul_zero]
  apply g.conv_double D f h (fun S σ => fieldY S f σ ^ n) (fun T σ => fieldY T f σ ^ m)
  · intro S σ τ e
    rw [fieldY_local S f σ τ e]
  · intro T σ τ e
    rw [fieldY_local T f σ τ e]
  · intro σ τ
    rw [agreement_Y, disagreement_Y]

private theorem repMass_sq (D : Finset V) (f : V → ℝ) (h : ℝ) :
    g.repMass f h D = 2 ^ D.card * (spinAvg (g.fieldWeight D f 1 h))^2 := by
  rw [repMass, conv_moment]
  simp only [pow_zero, mul_one, twoAvg_left, sq]

private def pairSpin (i j : V) (S : Finset V) (σ : V → Bool) : ℝ :=
  if i ∈ S ∧ j ∈ S then DSS.sgn (σ i) * DSS.sgn (σ j) else 0

private theorem repPair_eq (f : V → ℝ) (i j : V) :
    g.repPair f i j = fun T => spinAvg fun σ =>
      g.fieldWeight T f 2 0 σ * pairSpin i j T σ := by
  funext T
  by_cases h : i ∈ T ∧ j ∈ T <;> simp [repPair, pairSpin, h, spinAvg]

omit [Fintype V] in
private theorem pairSpin_disagree (D : Finset V) (i j : V) (hi : i ∈ D) (hj : j ∈ D)
    (σ τ : V → Bool) :
    pairSpin i j (D \ agreement D σ τ) σ =
      (DSS.sgn (σ i) - DSS.sgn (τ i)) * (DSS.sgn (σ j) - DSS.sgn (τ j)) / 4 := by
  rw [pairSpin, disagreement]
  by_cases ei : σ i = τ i
  · simp [ei]
  by_cases ej : σ j = τ j
  · simp [ej]
  simp only [Finset.mem_filter, hi, hj, ei, ej, true_and, ne_eq, not_false_eq_true,
    ite_true, sgn_ne ei, sgn_ne ej]
  ring

private theorem conv_pair (D : Finset V) (f : V → ℝ) (h : ℝ)
    (i j : V) (hi : i ∈ D) (hj : j ∈ D) :
    conv (g.repMoment f h 0) (g.repPair f i j) D =
      2 ^ D.card * twoAvg (g.fieldWeight D f 1 h) (fun σ τ =>
        (DSS.sgn (σ i) - DSS.sgn (τ i)) * (DSS.sgn (σ j) - DSS.sgn (τ j)) / 4) := by
  rw [repPair_eq]
  unfold repMoment
  simp only [pow_zero]
  apply g.conv_double D f h (fun _ _ => 1) (pairSpin i j)
  · intros; rfl
  · intro T σ τ e
    by_cases hT : i ∈ T ∧ j ∈ T
    · simp [pairSpin, hT, e i hT.1, e j hT.2]
    · simp [pairSpin, hT]
  · intro σ τ
    rw [one_mul, pairSpin_disagree D i j hi hj]

/-- The coupling sums over labels. In particular parallel edges retain all
their individual contributions to the Hamiltonian. -/
private theorem fieldWeight_univ (f : V → ℝ) (h : ℝ) :
    g.fieldWeight Finset.univ f 1 h =
      DSS.mass g.fieldCoupling (fun i => h * f i) := by
  funext σ
  rw [fieldWeight, DSS.mass, DSS.hamiltonian]
  simp only [fieldY, Finset.mul_sum, ← mul_assoc, one_mul]
  congr 2
  unfold fieldCoupling
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := g.edges Finset.univ)]
  simp

private theorem spinAvg_field (f : V → ℝ) (h : ℝ) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => g.fieldWeight Finset.univ f 1 h σ * F σ) =
      spinAvg (g.fieldWeight Finset.univ f 1 h) *
        DSS.average g.fieldCoupling (fun i => h * f i) F := by
  rw [fieldWeight_univ, spinAvg, spinAvg, DSS.average]
  have hp := DSS.part_pos g.fieldCoupling (fun i => h * f i)
  unfold DSS.part at hp ⊢
  field_simp
  rw [mul_comm]
  congr 2 <;> ext σ <;> simp

private theorem spinAvg_fieldY (f : V → ℝ) (h : ℝ) :
    spinAvg (fun σ => g.fieldWeight Finset.univ f 1 h σ * fieldY Finset.univ f σ) =
      spinAvg (g.fieldWeight Finset.univ f 1 h) * g.fieldMean f h := by
  rw [spinAvg_field, fieldMean]
  congr 1
  simp only [fieldY, DSS.mean, DSS.average, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

private theorem replica_mean (f : V → ℝ) (h : ℝ) :
    conv (g.repMoment f h 1) (g.repMoment f 0 0) Finset.univ =
      g.repMass f h Finset.univ * g.fieldMean f h := by
  rw [conv_moment, repMass_sq]
  simp only [pow_one, pow_zero, mul_one]
  have plus (Y : (V → Bool) → ℝ) :
      (fun σ τ => (Y σ + Y τ) / 2) = (fun σ τ => (1 / 2 : ℝ) * (Y σ + Y τ)) := by
    funext σ τ; ring
  rw [plus, twoAvg_scale, twoAvg_add, twoAvg_left, twoAvg_right, spinAvg_fieldY]
  ring

private theorem twoAvg_diff (w A B : (V → Bool) → ℝ) :
    2 * twoAvg w (fun σ τ => (A σ - A τ) * (B σ - B τ) / 4) =
      spinAvg w * spinAvg (fun σ => w σ * (A σ * B σ)) -
        spinAvg (fun σ => w σ * A σ) * spinAvg (fun σ => w σ * B σ) := by
  have e : (fun σ τ => (A σ - A τ) * (B σ - B τ) / 4) =
      (fun σ τ => (1 / 4 : ℝ) *
        ((A σ * B σ + A τ * B τ) - (A σ * B τ + B σ * A τ))) := by
    funext σ τ; ring
  rw [e, twoAvg_scale, twoAvg_sub, twoAvg_add, twoAvg_add, twoAvg_left, twoAvg_right,
    twoAvg_prod, twoAvg_prod]
  ring

private theorem replica_cov (f : V → ℝ) (h : ℝ) (i j : V) :
    2 * conv (g.repMoment f h 0) (g.repPair f i j) Finset.univ =
      g.repMass f h Finset.univ * g.fieldCov f h i j := by
  rw [conv_pair g _ f h i j (Finset.mem_univ i) (Finset.mem_univ j), repMass_sq,
    mul_left_comm, twoAvg_diff _ (fun σ => DSS.sgn (σ i)) (fun σ => DSS.sgn (σ j))]
  simp only [spinAvg_field, fieldCov, DSS.correlation, DSS.mean]
  ring

variable [DecidableEq E]

private theorem replica_pair (f : V → ℝ) (i j : V) (D : Finset V) :
    2 * conv (g.repMoment f 0 0) (g.repPair f i j) D =
      g.repMass f 0 D * g.domainCorr i j D := by
  by_cases h : i ∈ D ∧ j ∈ D
  · rw [conv_pair g D f 0 i j h.1 h.2, repMass_sq, domainCorr, ite_eq_left h,
      mul_left_comm, twoAvg_diff _ (fun σ => DSS.sgn (σ i)) (fun σ => DSS.sgn (σ j)),
      zeroPair g f D i j h.1 h.2, zeroFirst, zeroFirst]
    ring
  · have he (S : Finset V) : ¬(i ∈ D \ S ∧ j ∈ D \ S) :=
      fun u => h ⟨Finset.sdiff_subset u.1, Finset.sdiff_subset u.2⟩
    simp only [domainCorr, h, conv, repPair, he, ite_false, mul_zero, Finset.sum_const_zero]

/-- In the combination of the fourth and mixed moments the odd mixed
monomials have a factor with zero first moment. The remaining terms give
the negative fourth cumulant. -/
private theorem replica_fourth (f : V → ℝ) (D : Finset V) :
    4 * (conv (g.repMoment f 0 4) (g.repMoment f 0 0) D -
      3 * conv (g.repMoment f 0 2) (g.repMoment f 0 2) D) =
      g.repMass f 0 D * g.domainDeficit f D := by
  have poly (Y : (V → Bool) → ℝ) :
      (fun σ τ => 4 * (((Y σ + Y τ) / 2) ^ 4 -
        3 * (((Y σ + Y τ) / 2) ^ 2 * ((Y σ - Y τ) / 2) ^ 2))) =
      (fun σ τ => 3 * (Y σ ^ 2 * Y τ ^ 2) +
        (Y σ ^ 3 * Y τ + Y σ * Y τ ^ 3) - (1 / 2 : ℝ) * (Y σ ^ 4 + Y τ ^ 4)) := by
    funext σ τ; ring
  rw [conv_moment, conv_moment, repMass_sq, domainDeficit]
  simp only [pow_zero, mul_one]
  rw [mul_left_comm (3 : ℝ), ← mul_sub, mul_left_comm (4 : ℝ),
    ← twoAvg_scale, ← twoAvg_sub, ← twoAvg_scale, poly, twoAvg_sub, twoAvg_add,
    twoAvg_add, twoAvg_scale, twoAvg_scale, twoAvg_add, twoAvg_left, twoAvg_right,
    twoAvg_prod, twoAvg_prod, twoAvg_prod]
  simp only [zeroFirstY, zeroSecond, zeroFourth]
  ring

/-- Independent replicas realize the field response and the zero-field
deficit by subset convolution, including on a proper induced subgraph. -/
theorem replicaIdentity (f : V → ℝ) : g.ReplicaIdentity f where
  mean := g.replica_mean f
  cov := g.replica_cov f
  pair := g.replica_pair f
  fourth := g.replica_fourth f

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
