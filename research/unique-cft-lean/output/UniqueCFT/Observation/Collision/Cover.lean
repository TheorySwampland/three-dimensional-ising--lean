module

public import UniqueCFT.Observation.Collision.Geometry
public import UniqueCFT.Observation.Collision.Branch

/-!
# Covering separated configurations by the collision cases

No measurable tie-breaking is needed. The cover is used with nonnegative
majorants and the number of ordered witnesses is charged explicitly.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

variable {X : Type*} [PseudoMetricSpace X] {n N : ℕ}
    {x : Fin n → X} {i j k q : Fin n} {ε : ℝ}

/-- Only this branch pays for the cancelled two-point derivative. -/
def Branch.correction : Branch N → Prop
  | .cancellation _ => True
  | _ => False

/-- A dyadic interval, open at the smaller end. -/
def Regime.bin (s : Regime) (d : Fin N) (r : ℝ) : Prop :=
  s.width d / 2 < r ∧ r ≤ s.width d

/-- The finite supply of levels needed for the chosen cutoff. -/
def Regime.Covers (s : Regime) (ε : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℝ, ε ≤ r → r ≤ s.l → ∃ d : Fin N, s.bin d r

theorem Regime.covers_exists (s : Regime) (hε : 0 < ε) :
    ∃ N, s.Covers ε N := s.finite_cover hε

namespace Geometry

variable (g : Geometry)

/-- Internal geometry common to every branch that uses a third point. -/
def cluster (x : Fin n → X) (i j k : Fin n) : Prop :=
  Nearest x i j ∧ g.small (dist (x i) (x j)) ∧ Third x i j k ∧
    g.A * dist (x j) (x k) < g.s.l

/-- A fourth label is too close for the separated triple estimate. -/
def crowded (x : Fin n → X) (i j k q : Fin n) : Prop :=
  Fourth x i j k q ∧ dist (x i) (x q) < g.A * span x i j k

/-- Support of a branch with the indicated ordered witnesses. -/
def legal (x : Fin n → X) (i j k q : Fin n) : Branch N → Prop
  | .single => g.alone x i
  | .cancellation d => g.isolated x i j ∧ g.s.bin d (dist (x i) (x j))
  | .pair d => g.isolated x i j ∧ g.outerPair x i j ∧ g.s.bin d (dist (x i) (x j))
  | .crowdedPair d u => g.cluster x i j k ∧ g.crowded x i j k q ∧ g.isolated x i j ∧
      g.s.bin d (dist (x i) (x j)) ∧ g.s.bin u (dist (x j) (x k))
  | .crowdedSingle d => g.cluster x i j k ∧ g.crowded x i j k q ∧ ¬g.isolated x i j ∧
      g.s.bin d (dist (x i) (x j))
  | .triple d u => g.cluster x i j k ∧ g.outerTriple x i j k ∧
      g.s.bin d (dist (x i) (x j)) ∧ g.s.bin u (dist (x j) (x k))
  | .crowdedTriple d u t => g.cluster x i j k ∧ Fourth x i j k q ∧
      g.A * span x i j k ≤ dist (x i) (x q) ∧ dist (x i) (x q) < g.s.l ∧
      g.s.bin d (dist (x i) (x j)) ∧ g.s.bin u (dist (x j) (x k)) ∧
      g.s.bin t (dist (x i) (x q))

private theorem cluster_cover (hc : g.s.Covers ε N) (hs : Separated ε x)
    (hcl : g.cluster x i j k) {d u : Fin N}
    (hd : g.s.bin d (dist (x i) (x j))) (hu : g.s.bin u (dist (x j) (x k))) :
    ∃ (q : Fin n) (b : Branch N), ¬b.correction ∧ g.legal x i j k q b := by
  by_cases ho : g.outerTriple x i j k
  · exact ⟨i, .triple d u, id, hcl, ho, hd, hu⟩
  unfold outerTriple at ho
  push Not at ho
  obtain ⟨a, hai, haj, hak, ha⟩ := ho
  obtain ⟨q, hq⟩ := fourth_exists x ⟨a, hai, haj, hak⟩
  have ht := (hq.2.2.2 a hai haj hak).trans_lt ha
  by_cases hr : dist (x i) (x q) < g.A * span x i j k
  · by_cases hp : g.isolated x i j
    · exact ⟨q, .crowdedPair d u, id, hcl, ⟨hq, hr⟩, hp, hd, hu⟩
    · exact ⟨q, .crowdedSingle d, id, hcl, ⟨hq, hr⟩, hp, hd⟩
  · obtain ⟨t, hbin⟩ := hc _ (hs i q hq.1) ht.le
    exact ⟨q, .crowdedTriple d u t, id, hcl, hq, le_of_not_gt hr, ht, hd, hu, hbin⟩

/-- Every label belongs to at least one of the six residual cases. -/
theorem main_cover (hc : g.s.Covers ε N) (hs : Separated ε x) (i : Fin n) :
    ∃ (j k q : Fin n) (b : Branch N), ¬b.correction ∧ g.legal x i j k q b := by
  by_cases hf : g.alone x i
  · exact ⟨i, i, i, .single, id, hf⟩
  unfold alone at hf
  push Not at hf
  obtain ⟨a, ha, hsmall⟩ := hf
  obtain ⟨j, hj⟩ := nearest_exists x ⟨a, ha⟩
  have hd := g.small_mono (hj.2 a ha) hsmall
  obtain ⟨d, hbin⟩ := hc _ (hs i j hj.1) (g.small_lt dist_nonneg hd).le
  by_cases ho : g.outerPair x i j
  · exact ⟨j, i, i, .pair d, id, g.isolated_of_outerPair hj hd ho, ho, hbin⟩
  unfold outerPair at ho
  push Not at ho
  obtain ⟨a, hai, haj, ha⟩ := ho
  obtain ⟨k, hk⟩ := third_exists x ⟨a, hai, haj⟩
  have ht := (mul_le_mul_of_nonneg_left (hk.2.2 a hai haj) g.A_pos.le).trans_lt ha
  have hk' : dist (x j) (x k) ≤ g.s.l :=
    (le_mul_of_one_le_left dist_nonneg (show 1 ≤ g.A by linarith [g.large])).trans ht.le
  obtain ⟨u, hubin⟩ := hc _ (hs j k hk.2.1) hk'
  obtain ⟨q, b, hb, he⟩ := g.cluster_cover hc hs ⟨hj, hd, hk, ht⟩ hbin hubin
  exact ⟨j, k, q, b, hb, he⟩

/-- An isolated pair also contributes its cancelled two-point term. -/
theorem correction_cover (hc : g.s.Covers ε N) (hs : Separated ε x)
    (h : g.isolated x i j) :
    ∃ b : Branch N, b.correction ∧ g.legal x i j i i b := by
  obtain ⟨d, hd⟩ := hc _ (hs i j h.1) (g.small_lt dist_nonneg h.2.1).le
  exact ⟨.cancellation d, trivial, h, hd⟩

end Geometry
end UniqueCFT.Observation.Collision
end
