module

public import StressTensor.IsingIII.RealTime.Word.Euclidean
public import StressTensor.IsingIII.RealTime.Pinch.Basic

/-! Split a positive imaginary gap into the right heat of one insertion
and the left heat of its successor. Both outer heat factors disappear
against the original invariant vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

theorem ordered_vector (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    {s t : Fin (n+1) → ℝ} {z : Fin (n+1) → Tube.PointC}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin (n+1), ∀ hi : i.val+1 < n+1,
      z i = Tube.timeAxis (vertical (t i + s ⟨i.val+1, hi⟩))) :
    Pinch.ordered P f hs ht (GNS.vacuum R) = (timeHeat R).T (s 0) (vector P f z) := by
  induction n with
  | zero =>
    rw [Pinch.ordered_succ, mul_apply_eq_comp, Pinch.sandwich_apply,
      Pinch.ordered_zero, one_apply_eq_self, vector_succ, vector_zero,
      Tube.Z_vacuum R (hz 0)]
    exact congrArg (fun x => (timeHeat R).T (s 0) ((P 0).field (f 0) x))
      (heat_vacuum R Diamond.time time_future (ht 0).le)
  | succ n ih =>
    have hd : z 0 = Tube.timeAxis (vertical (t 0 + s (Fin.succ 0))) := hg 0 (by simp)
    have he := ih (Fin.tail P) (Fin.tail f) (s := fun i => s i.succ) (t := fun i => t i.succ)
      (z := Fin.tail z) (fun i => hs i.succ) (fun i => ht i.succ) (fun i => hz i.succ)
      (fun i hi => hg i.succ (Nat.succ_lt_succ hi))
    rw [Pinch.ordered_succ, mul_apply_eq_comp, Pinch.sandwich_apply, he,
      vector_succ P f z, hd, Tube.Z_heat R (add_nonneg (ht 0).le (hs (Fin.succ 0)).le),
      (timeHeat R).add _ _ (ht 0).le (hs (Fin.succ 0)).le]

theorem ordered (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    {s t : Fin n → ℝ} {z : Fin n → Tube.PointC}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
      z i = Tube.timeAxis (vertical (t i + s ⟨i.val+1, hi⟩))) :
    scalar P f z = ⟪GNS.vacuum R, Pinch.ordered P f hs ht (GNS.vacuum R)⟫_ℂ := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [scalar, ordered_vector P f hs ht hz hg, ← Transverse.E_real, Transverse.E_inner (hs 0).le]
    exact congrArg (fun x => ⟪x, vector P f z⟫_ℂ)
      (heat_vacuum R Diamond.time time_future (hs 0).le).symm

end StressTensor.IsingIII.RealTime.Word
end
