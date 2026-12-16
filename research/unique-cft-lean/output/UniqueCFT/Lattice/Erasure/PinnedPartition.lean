module

public import UniqueCFT.Lattice.Cluster.Monotone
public import UniqueCFT.Lattice.Mirror.Doubled
public import NonGaussianQFT.Current.Ratio
import IsingI.PositiveCurrent.Independent

/-!
# The wired partition function as a function of the domain

Fixing a common spin on a set replaces certain edge interactions by
single-site terms or constants. All coefficients stay ferromagnetic, so
the partition sum is log-supermodular in the retained edge set. The fair
spin mass of the constraint does not depend on the retained domain.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Pin the prescribed absolute colors on A. -/
def colors (A : Finset V) (η σ : V → Bool) := ∀ v ∈ A, σ v = η v

/-- Number of distinct constant patterns, including an empty terminal set. -/
def orientations (A : Finset V) : ℝ := if A.Nonempty then 2 else 1

omit [Fintype V] [DecidableEq V] in
theorem orientations_pos (A : Finset V) : 0 < orientations A := by
  unfold orientations
  split <;> norm_num

/-- Choose the positive orientation of a wired spin. -/
theorem spinAvg_wire (A : Finset V) (F : (V → Bool) → ℝ)
    (hf : ∀ σ, F (fun v => !σ v) = F σ) :
    spinAvg (fun σ => if fkWired A ∅ σ then F σ else 0) =
      orientations A * spinAvg (fun σ => if colors A (fun _ => true) σ then F σ else 0) := by
  by_cases h : A.Nonempty
  · let H (σ : V → Bool) := if colors A (fun _ => true) σ then F σ else 0
    let flip : (V → Bool) → (V → Bool) := fun σ v => !σ v
    have hinv : Function.Involutive flip := by intro σ; funext v; simp [flip]
    have hsum : (∑ σ, H (flip σ)) = ∑ σ, H σ := Equiv.sum_comp (hinv.toPerm flip) H
    have he (σ : V → Bool) : (if fkWired A ∅ σ then F σ else 0) = H σ + H (flip σ) := by
      obtain ⟨a, ha⟩ := h
      by_cases hw : fkWired A ∅ σ
      · have hc (v : V) (hv : v ∈ A) := hw.1 v hv a ha
        have he (b : Bool) : colors A (fun _ => b) σ ↔ σ a = b :=
          ⟨fun t => t a ha, fun t v hv => (hc v hv).trans t⟩
        have hn : colors A (fun _ => true) (flip σ) ↔ colors A (fun _ => false) σ := by
          simp [colors, flip]
        have hf' : F (flip σ) = F σ := hf σ
        cases hs : σ a <;> simp [hw, H, hn, he, hs, hf']
      · have hn : ¬ colors A (fun _ => true) σ := fun t =>
          hw ⟨fun v hv w hw => (t v hv).trans (t w hw).symm, by simp⟩
        have hn' : ¬ colors A (fun _ => true) (flip σ) := by
          intro t
          refine hw ⟨fun v hv w hw => ?_, by simp⟩
          simpa [flip] using (t v hv).trans (t w hw).symm
        simp [hw, H, hn, hn']
    rw [orientations, ite_eq_left h, spinAvg, spinAvg]
    simp only [he, Finset.sum_add_distrib, hsum]
    change ((∑ σ, H σ) + ∑ σ, H σ) / _ = 2 * ((∑ σ, H σ) / _)
    ring
  · have ha := Finset.not_nonempty_iff_eq_empty.mp h
    simp [ha, orientations, colors, fkWired]

variable (g : Graph V E) (A : Finset V)

open FiniteSpin

private def pinTerm (x : V) : V → ℕ :=
  if x ∈ A then 0 else Pi.single x 1

private def pinEdge (e : E) : V → ℕ :=
  pinTerm A (g.left e) + pinTerm A (g.right e)

private def setPlus (σ : V → Bool) (v : V) : Bool := if v ∈ A then true else σ v

private theorem monomial_pinTerm (x : V) (σ : V → Bool) :
    monomial (pinTerm A x) σ = DSS.sgn (setPlus A σ x) := by
  by_cases h : x ∈ A
  · simp [pinTerm, h, setPlus, DSS.sgn]
  · rw [pinTerm, ite_eq_right h, monomial_single]
    simp [setPlus, h, sign, DSS.sgn]

omit [DecidableEq E] in
private theorem setPlus_weight (S : Finset V) (σ : V → Bool) :
    g.fieldWeight S 0 1 0 (setPlus A σ) =
      boltzmann (g.edges S) (pinEdge g A) g.coupling σ := by
  simp only [fieldWeight, one_mul, zero_mul, add_zero, boltzmann, pinEdge, monomial_add,
    monomial_pinTerm, mul_assoc]

omit [DecidableEq E] in
private theorem pinned_factor (S : Finset V) :
    fkWiredZ g S (fkWired A ∅) =
      (orientations A * spinFraction (colors A (fun _ => true)) / 2 ^ Fintype.card V) *
        numerator (g.edges S) (pinEdge g A) g.coupling 0 := by
  have hf (σ : V → Bool) : g.fieldWeight S 0 1 0 (fun v => !σ v) = g.fieldWeight S 0 1 0 σ := by
    simp only [fieldWeight, zero_mul, add_zero, DSS.sgn_neg, mul_neg, neg_mul, neg_neg]
  unfold fkWiredZ
  simp only [mul_ite, mul_one, mul_zero]
  rw [spinAvg_wire A _ hf]
  let f (σ : V → Bool) : ℝ := if colors A (fun _ => true) σ then 1 else 0
  let k (σ : V → Bool) := g.fieldWeight S 0 1 0 (setPlus A σ)
  have he (σ : V → Bool) :
      (if colors A (fun _ => true) σ then g.fieldWeight S 0 1 0 σ else 0) = f σ * k σ := by
    by_cases h : colors A (fun _ => true) σ
    · have ht : setPlus A σ = σ := by
        funext v
        by_cases hv : v ∈ A
        · exact (ite_eq_left hv).trans (h v hv).symm
        · exact ite_eq_right hv
      simp [f, k, h, ht]
    · simp [f, h]
  have hprod : spinAvg (fun σ => f σ * k σ) = spinAvg f * spinAvg k := by
    apply spinAvg_mul_of_disjoint (S := A) (T := Finset.univ \ A) Finset.disjoint_sdiff
    · intro σ τ e
      have hh : colors A (fun _ => true) σ ↔ colors A (fun _ => true) τ :=
        forall_congr' fun v => forall_congr' fun hv => by rw [e v hv]
      simp [f, hh]
    · intro σ τ e
      have hh : setPlus A σ = setPlus A τ := by
        funext v
        by_cases hv : v ∈ A
        · simp [setPlus, hv]
        · simp [setPlus, hv, e v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)]
      rw [show k σ = g.fieldWeight S 0 1 0 (setPlus A σ) from rfl, hh]
  simp only [he, hprod]
  change orientations A * (spinFraction (colors A (fun _ => true)) * spinAvg k) = _
  simp only [k, spinAvg, setPlus_weight, numerator, monomial_zero, mul_one]
  ring

/-- Log-supermodularity of the partition sum with a fixed set of
wired vertices, including domains which omit some of those vertices. -/
theorem wired_partition_lattice (S T : Finset V) :
    fkWiredZ g S (fkWired A ∅) * fkWiredZ g T (fkWired A ∅) ≤
      fkWiredZ g (S ∩ T) (fkWired A ∅) * fkWiredZ g (S ∪ T) (fkWired A ∅) := by
  have hi : g.edges S ∩ g.edges T = g.edges (S ∩ T) := by ext; simp; tauto
  have hu : g.edges S ∪ g.edges T ⊆ g.edges (S ∪ T) :=
    Finset.union_subset (g.edges_mono Finset.subset_union_left)
      (g.edges_mono Finset.subset_union_right)
  have h := (partition_logSupermodular (g.edges S) (g.edges T) (pinEdge g A)
    g.coupling g.nonneg).trans
      (mul_le_mul_of_nonneg_left (partition_mono hu _ _ g.nonneg) (partition_pos _ _ _).le)
  rw [hi] at h
  simp only [pinned_factor]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (numerator (g.edges (S ∩ T)) _ _ _)]
  exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)

end UniqueCFT.Erasure

end
