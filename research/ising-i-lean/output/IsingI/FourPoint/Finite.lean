module

public import IsingI.FourPoint.Trial
import Mathlib.Algebra.BigOperators.Field
import NonGaussianQFT.Current.Cost
import NonGaussianQFT.Current.Hit
import NonGaussianQFT.Current.LabelSum
import NonGaussianQFT.Current.Pairing
import NonGaussianQFT.Current.Visit

/-! Four free endpoints in a finite graph. The vacuum partition function
is the only denominator. In particular no source sector has to be nonempty. -/

@[expose] public section
noncomputable section
namespace IsingI.FourPoint

open Classical ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type}

/-- Product of the four two-point functions at one visit site. -/
def arms (G : V → V → ℝ) (a b c d x : V) : ℝ :=
  G a x * G b x * G c x * G d x

/-- The two possible orders for the visits at x and y. -/
def orders (G : V → V → ℝ) (x y i j : V) : ℝ :=
  G i x * G j y + G i y * G j x

/-- Sum over the three distinct choices of a labelled partner for a. -/
def bubbleForm (G : V → V → ℝ) (S : Finset V) (w : V → ℝ) (a b c d : V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, w x * w y *
    (G x y ^ 2 * pairing (orders G x y) a b c d)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

/-- J is one half of the negative fourth cumulant. -/
def joint (D : Finset V) (a b c d : V) : ℝ :=
  (pairing (g.corr D) a b c d - g.Z D (pair a b + pair c d) / g.Z D 0) / 2

/-- The two-site visit mass, including the normalized source weight. -/
def visits (D : Finset V) (a b x y : V) : ℝ :=
  g.visitTwo D a b x y / g.Z D 0 ^ 2

theorem corr_symm (D : Finset V) (x y : V) :
    g.corr D x y = g.corr D y x := by
  rw [Graph.corr, Graph.corr, pair_comm]

theorem partition_deficit (D : Finset V) (a b c d : V) :
    g.deficit D a b c d = 2 * joint g D a b c d * g.Z D 0 ^ 2 := by
  have hz := g.Z_pos D
  simp only [Graph.deficit, joint, pairing, g.Z_pair_eq]
  field_simp

theorem joint_nonneg (D : Finset V) (a b c d : V) :
    0 ≤ joint g D a b c d := by
  have hj : 0 ≤ g.joinedMass D a b c d := by
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    refine mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
    dsimp only
    split <;> norm_num
  have hd := (g.deficit_eq D a b c d).symm.trans (partition_deficit g D a b c d)
  apply nonneg_of_mul_nonneg_left _ (pow_pos (g.Z_pos D) 2)
  linarith only [hd, hj]

/-- Equation (2), the double visit. -/
theorem visits_bounds {D : Finset V} {a b x y : V}
    (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ visits g D a b x y ∧
      visits g D a b x y ≤ g.corr D x y * orders (g.corr D) x y a b := by
  have hz := pow_pos (g.Z_pos D) 2
  constructor
  · refine div_nonneg ?_ hz.le
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    refine mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
    dsimp only
    split <;> norm_num
  · apply (div_le_iff₀ hz).mpr
    refine (g.visitTwo_le ha hb hx hy).trans_eq ?_
    rw [orders, corr_symm g D y b, corr_symm g D x b, corr_symm g D y x]
    ring

/-- Equation (2), the hit cost for one pairing. -/
theorem hit_cost {D : Finset V} {a b c d : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    g.hitMass D a b c d / g.Z D 0 ^ 4 ≤ 2 * joint g D a b c d := by
  apply (div_le_iff₀ (pow_pos (g.Z_pos D) 4)).mpr
  refine (g.hitMass_le ha hb hc hd).trans_eq ?_
  rw [← g.deficit_eq, partition_deficit]
  ring

/-- Equation (2), two eligible choices of partner, keeping the labels fixed. -/
theorem two_partners (D : Finset V) (a b c d x : V) :
    2 * arms (g.corr D) a b c d x ≤
      (g.hitAt D a b c d x + g.hitAt D a c b d x + g.hitAt D a d b c x) / g.Z D 0 ^ 4 := by
  apply (le_div_iff₀ (pow_pos (g.Z_pos D) 4)).mpr
  refine le_trans (le_of_eq ?_) (g.le_hitAt D a b c d x)
  rw [pair_comm x b, pair_comm x c, pair_comm x d]
  simp only [arms, g.Z_pair_eq]
  ring

/-- The total second moment of the visit count, taken over all pairings. -/
def second (D S : Finset V) (w : V → ℝ) (a b c d : V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, w x * w y *
    pairing (fun i j => visits g D i j x y) a b c d

private theorem second_eq (D S : Finset V) (w : V → ℝ) (a b c d : V) :
    second g D S w a b c d = (∑ x ∈ S, ∑ y ∈ S, w x * w y *
      pairing (fun i j => g.visitTwo D i j x y) a b c d) / g.Z D 0 ^ 4 := by
  simp only [second, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hz := g.Z_pos D
  unfold pairing visits
  field_simp

/-- Equation (3), first line, including the exact normalized hit mass. -/
theorem hit_second (D S : Finset V) (w : V → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (a b c d : V) :
    4 * (∑ x ∈ S, w x * arms (g.corr D) a b c d x) ^ 2 ≤
      ((g.hitMass D a b c d + g.hitMass D a c b d + g.hitMass D a d b c) / g.Z D 0 ^ 4) *
        second g D S w a b c d := by
  have h₁ : 2 * (∑ x ∈ S, w x * arms (g.corr D) a b c d x) ≤
      (∑ x ∈ S, w x * (g.hitAt D a b c d x + g.hitAt D a c b d x +
        g.hitAt D a d b c x)) / g.Z D 0 ^ 4 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [mul_left_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (two_partners g D a b c d x) (hw x hx)
  have h₀ : 0 ≤ 2 * (∑ x ∈ S, w x * arms (g.corr D) a b c d x) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (g.corr_nonneg _ _ _) (g.corr_nonneg _ _ _))
      (g.corr_nonneg _ _ _)) (g.corr_nonneg _ _ _)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
  refine ((sq_le_sq₀ h₀ (h₀.trans h₁)).mpr h₁).trans ?_
  rw [second_eq, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (three_trials_cs g D S w a b c d) (sq_nonneg _)

theorem hit_sum {D : Finset V} {a b c d : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    (g.hitMass D a b c d + g.hitMass D a c b d + g.hitMass D a d b c) / g.Z D 0 ^ 4 ≤
      6 * joint g D a b c d := by
  have hac : pair a c + pair b d = pair a b + pair c d := by unfold pair; ac_rfl
  have had : pair a d + pair b c = pair a b + pair c d := by unfold pair; ac_rfl
  have h₁ : joint g D a c b d = joint g D a b c d := by
    simp only [joint, pairing, hac, corr_symm g D c b]
    ring
  have h₂ : joint g D a d b c = joint g D a b c d := by
    simp only [joint, pairing, had, corr_symm g D d b, corr_symm g D d c]
    ring
  rw [add_div, add_div]
  refine (add_le_add (add_le_add (hit_cost g ha hb hc hd) (hit_cost g ha hc hb hd))
    (hit_cost g ha hd hb hc)).trans_eq ?_
  rw [h₁, h₂]
  ring

private theorem visits_pair {D : Finset V} {a b c d x y : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ pairing (fun i j => visits g D i j x y) a b c d ∧
    pairing (fun i j => visits g D i j x y) a b c d ≤
      g.corr D x y ^ 2 * pairing (orders (g.corr D) x y) a b c d := by
  have hp {i j k l : V} (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hl : l ∈ D) :
      0 ≤ visits g D i j x y * visits g D k l x y ∧
        visits g D i j x y * visits g D k l x y ≤
          g.corr D x y ^ 2 * (orders (g.corr D) x y i j * orders (g.corr D) x y k l) := by
    obtain ⟨hu, hu'⟩ := visits_bounds g hi hj hx hy
    obtain ⟨hv, hv'⟩ := visits_bounds g hk hl hx hy
    refine ⟨mul_nonneg hu hv, (mul_le_mul hu' hv' hv (hu.trans hu')).trans_eq ?_⟩
    ring
  obtain ⟨h₁, h₁'⟩ := hp ha hb hc hd
  obtain ⟨h₂, h₂'⟩ := hp ha hc hb hd
  obtain ⟨h₃, h₃'⟩ := hp ha hd hb hc
  refine ⟨add_nonneg (add_nonneg h₁ h₂) h₃, ?_⟩
  rw [pairing, pairing, mul_add, mul_add]
  exact add_le_add (add_le_add h₁' h₂') h₃'

theorem second_bounds {D S : Finset V} {w : V → ℝ} {a b c d : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hS : S ⊆ D) (hw : ∀ x ∈ S, 0 ≤ w x) :
    0 ≤ second g D S w a b c d ∧
      second g D S w a b c d ≤ bubbleForm (g.corr D) S w a b c d := by
  constructor
  · exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      mul_nonneg (mul_nonneg (hw x hx) (hw y hy))
        (visits_pair g ha hb hc hd (hS hx) (hS hy)).1
  · exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (visits_pair g ha hb hc hd (hS hx) (hS hy)).2
        (mul_nonneg (hw x hx) (hw y hy))

/-- Equation (3), second line. Each of the three hit costs is at most 2J. -/
theorem second_moment {D S : Finset V} {w : V → ℝ} {a b c d : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hS : S ⊆ D) (hw : ∀ x ∈ S, 0 ≤ w x) :
    4 * (∑ x ∈ S, w x * arms (g.corr D) a b c d x) ^ 2 ≤
      6 * joint g D a b c d * second g D S w a b c d :=
  (hit_second g D S w hw a b c d).trans
    (mul_le_mul_of_nonneg_right (hit_sum g ha hb hc hd)
      (second_bounds g ha hb hc hd hS hw).1)

/-- Equation (4), for arbitrary nonnegative visit weights in any finite graph. -/
theorem finite_bubble {D S : Finset V} {w : V → ℝ} {a b c d : V}
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (hS : S ⊆ D) (hw : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * arms (g.corr D) a b c d x) ^ 2 ≤
      (3 / 2) * joint g D a b c d * bubbleForm (g.corr D) S w a b c d := by
  have h := (second_moment g ha hb hc hd hS hw).trans
    (mul_le_mul_of_nonneg_left (second_bounds g ha hb hc hd hS hw).2
      (mul_nonneg (by norm_num) (joint_nonneg g D a b c d)))
  linarith only [h]

end IsingI.FourPoint
end
