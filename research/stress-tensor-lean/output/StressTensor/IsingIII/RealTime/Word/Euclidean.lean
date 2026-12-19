module

public import StressTensor.IsingIII.RealTime.Word.Holomorphic

/-! Evaluation on the imaginary time axis. Nonnegative gaps give the
actual heat recursion. Strictly positive gaps also give products of
bounded operators on the entire physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

def heatWord : {n : ℕ} → (Fin n → PointMatrix R) → (Fin n → 𝓢(Point 2, ℂ)) →
    (Fin n → ℝ) → GNS.space R
  | 0, _, _, _ => GNS.vacuum R
  | _+1, P, f, d => (P 0).field (f 0)
      ((timeHeat R).T (d 0) (heatWord (Fin.tail P) (Fin.tail f) (Fin.tail d)))

theorem heatWord_zero (P : Fin 0 → PointMatrix R) (f : Fin 0 → 𝓢(Point 2, ℂ))
    (d : Fin 0 → ℝ) : heatWord P f d = GNS.vacuum R := rfl

theorem heatWord_succ (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    (d : Fin (n+1) → ℝ) :
    heatWord P f d = (P 0).field (f 0)
      ((timeHeat R).T (d 0) (heatWord (Fin.tail P) (Fin.tail f) (Fin.tail d))) := rfl

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    {d : Fin n → ℝ} {z : Fin n → Tube.PointC}

theorem euclidean (hd : ∀ i, 0 ≤ d i) :
    vector P f (fun i => Tube.timeAxis (vertical (d i))) = heatWord P f d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vector_succ, heatWord_succ, Tube.Z_heat R (hd 0)]
    exact congrArg (fun x => (P 0).field (f 0) ((timeHeat R).T (d 0) x))
      (ih (Fin.tail P) (Fin.tail f) (d := Fin.tail d) (fun i => hd i.succ))

theorem heatWord_smooth (hd : ∀ i, 0 ≤ d i) : Smooth R (heatWord P f d) := by
  rw [← euclidean P f hd]
  exact smooth P f (fun i => Tube.heat_closed (hd i))

theorem heatWord_bound (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    graphNorm k (heatWord P f d) ≤ size P f k := by
  rw [← euclidean P f hd]
  exact bound P f (fun i => Tube.heat_closed (hd i)) k

/-- Product criterion with a bounded representative for every letter. -/
theorem vector_prod (B : Fin n → GNS.space R →L[ℂ] GNS.space R)
    (hz : ∀ i, z i ∈ Tube.closed)
    (hB : ∀ i x, Smooth R x → B i x = (P i).field (f i) (Tube.Z R (z i) x)) :
    vector P f z = (List.ofFn B).prod (GNS.vacuum R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : ∀ i, Fin.tail z i ∈ Tube.closed := fun i => hz i.succ
    rw [vector_succ, List.ofFn_succ, List.prod_cons,
      ← hB 0 _ (smooth (Fin.tail P) (Fin.tail f) ht),
      ih (Fin.tail P) (Fin.tail f) (Fin.tail B) ht (fun i => hB i.succ)]
    rfl

theorem tube_prod (hz : ∀ i, z i ∈ Tube.region) :
    vector P f z =
      (List.ofFn fun i => (P i).tubePower (f i) 0 (z i)).prod (GNS.vacuum R) :=
  vector_prod P f _ (fun i => Tube.region_closed (hz i))
    (fun i x _ => (P i).tubePower_apply (f i) (hz i) 0 x)

theorem euclidean_prod (hd : ∀ i, 0 < d i) :
    vector P f (fun i => Tube.timeAxis (vertical (d i))) =
      (List.ofFn fun i => (P i).heated (f i) (hd i)).prod (GNS.vacuum R) := by
  refine vector_prod P f _ (fun i => Tube.heat_closed (hd i).le) ?_
  intro i x _
  rw [PointMatrix.heated_apply, Tube.Z_heat R (hd i).le]

theorem heatWord_prod (hd : ∀ i, 0 < d i) :
    heatWord P f d = (List.ofFn fun i => (P i).heated (f i) (hd i)).prod (GNS.vacuum R) := by
  rw [← euclidean P f (fun i => (hd i).le), euclidean_prod P f hd]

end StressTensor.IsingIII.RealTime.Word
end
