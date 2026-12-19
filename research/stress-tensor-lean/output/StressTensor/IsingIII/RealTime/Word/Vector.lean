module

public import StressTensor.IsingIII.RealTime.Word.Heat
public import StressTensor.IsingIII.RealTime.Tube.Graph
public import UniqueCFT.Conformal.Spectrum.Ground

/-! Mixed words of smeared fields. An index labels the field and the
complex displacement immediately to its right. The final displacement
acts on the invariant vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

/-- All letters act in the same reconstructed Hilbert space. -/
def vector : {n : ℕ} → (Fin n → PointMatrix R) → (Fin n → 𝓢(Point 2, ℂ)) →
    (Fin n → Tube.PointC) → GNS.space R
  | 0, _, _, _ => GNS.vacuum R
  | _+1, P, f, z => (P 0).field (f 0)
      (Tube.Z R (z 0) (vector (Fin.tail P) (Fin.tail f) (Fin.tail z)))

theorem vector_zero (P : Fin 0 → PointMatrix R) (f : Fin 0 → 𝓢(Point 2, ℂ))
    (z : Fin 0 → Tube.PointC) : vector P f z = GNS.vacuum R := rfl

theorem vector_succ (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    (z : Fin (n+1) → Tube.PointC) :
    vector P f z = (P 0).field (f 0)
      (Tube.Z R (z 0) (vector (Fin.tail P) (Fin.tail f) (Fin.tail z))) := rfl

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ)) {z w : Fin n → Tube.PointC}

theorem vector_cons (A : PointMatrix R) (g : 𝓢(Point 2, ℂ)) (u : Tube.PointC)
    (z : Fin n → Tube.PointC) :
    vector (Fin.cons A P) (Fin.cons g f) (Fin.cons u z) =
      A.field g (Tube.Z R u (vector P f z)) := by
  rw [vector_succ, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero,
    Fin.tail_cons, Fin.tail_cons, Fin.tail_cons]

def scalar (z : Fin n → Tube.PointC) : ℂ := ⟪GNS.vacuum R, vector P f z⟫_ℂ

theorem scalar_zero (P : Fin 0 → PointMatrix R) (f : Fin 0 → 𝓢(Point 2, ℂ))
    (z : Fin 0 → Tube.PointC) : scalar P f z = 1 := GNS.vacuum_normalized R

/-- Only the displacements between consecutive letters matter. -/
theorem vector_congr (hz : ∀ i, z i ∈ Tube.closed) (hw : ∀ i, w i ∈ Tube.closed)
    (he : ∀ i : Fin n, i.val + 1 < n → z i = w i) : vector P f z = vector P f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vector_succ, vector_succ]
    cases n with
    | zero =>
      rw [vector_zero, vector_zero, Tube.Z_vacuum R (hz 0), Tube.Z_vacuum R (hw 0)]
    | succ n =>
      have ht := ih (Fin.tail P) (Fin.tail f) (z := Fin.tail z) (w := Fin.tail w)
        (fun i => hz i.succ) (fun i => hw i.succ)
        (fun i hi => he i.succ (Nat.succ_lt_succ hi))
      rw [ht, he 0 (by simp)]

theorem smooth (hz : ∀ i, z i ∈ Tube.closed) : Smooth R (vector P f z) := by
  induction n with
  | zero => exact GNS.vector_smooth R Diamond.time []
  | succ n ih =>
    exact (P 0).smooth (f 0) (Tube.smooth_Z R (hz 0)
      (ih (Fin.tail P) (Fin.tail f) (z := Fin.tail z) (fun i => hz i.succ)))

theorem vacuum_norm (R : WightmanFamily 2) : ‖GNS.vacuum R‖ = 1 := by
  have h := congrArg Complex.re (GNS.vacuum_normalized R)
  rw [show (⟪GNS.vacuum R, GNS.vacuum R⟫_ℂ).re = ‖GNS.vacuum R‖^2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.one_re] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

theorem vacuum_graph (R : WightmanFamily 2) (k : ℕ) : graphNorm k (GNS.vacuum R) = 1 := by
  have hs : Band.shift (evolution R) (GNS.vacuum R) = GNS.vacuum R := by
    rw [Band.shift, (zero_energy_of_fixed (evolution R) (GNS.timeGroup_vacuum R Diamond.time)).2,
      add_zero]
  rw [graphNorm, Function.iterate_fixed hs, vacuum_norm]

/-- The cost at position `i` uses exactly three additional powers for
each letter to its left. No estimate depends on the displacements. -/
def size (k : ℕ) : ℝ :=
  ∏ i : Fin n, (P i).constant (k + 3*i.val) * Oscillation.testSize (k + 3*i.val + 5) (f i)

theorem size_succ (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ)) (k : ℕ) :
    size P f k = (P 0).constant k * Oscillation.testSize (k+5) (f 0) *
      size (Fin.tail P) (Fin.tail f) (k+3) := by
  have hi (i : Fin n) : k + 3*i.succ.val = k + 3 + 3*i.val := by
    rw [Fin.val_succ]
    omega
  unfold size
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, mul_zero, add_zero, hi, Fin.tail]

theorem bound (hz : ∀ i, z i ∈ Tube.closed) (k : ℕ) :
    graphNorm k (vector P f z) ≤ size P f k := by
  induction n generalizing k with
  | zero => simp only [vector_zero, vacuum_graph, size, Finset.univ_eq_empty,
      Finset.prod_empty, le_refl]
  | succ n ih =>
    have hc : ∀ i, Fin.tail z i ∈ Tube.closed := fun i => hz i.succ
    have hs := smooth (Fin.tail P) (Fin.tail f) hc
    rw [vector_succ, size_succ]
    exact ((P 0).loss _ (Tube.smooth_Z R (hz 0) hs) k).trans
      (mul_le_mul_of_nonneg_left ((Tube.norm_power_Z R (hz 0) hs _).trans
        (ih (Fin.tail P) (Fin.tail f) hc (k+3)))
        (mul_nonneg ((P 0).constant_nonneg k) (Oscillation.testSize_nonneg _ _)))

theorem scalar_bound (hz : ∀ i, z i ∈ Tube.closed) : ‖scalar P f z‖ ≤ size P f 0 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [vacuum_norm, one_mul]
  exact bound P f hz 0

end StressTensor.IsingIII.RealTime.Word
end
