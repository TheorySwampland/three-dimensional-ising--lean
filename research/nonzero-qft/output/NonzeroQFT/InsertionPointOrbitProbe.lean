module

public import NonzeroQFT.InsertionOS
public import NonzeroQFT.InsertionPointOrbitGeometry
public import NonzeroQFT.InsertionPointProbe
import NonzeroQFT.RegularityMoment
import Mathlib.Data.List.OfFn

/-! The probe tuple of a finite smeared midpoint-insertion orbit. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom

variable {μ : FieldLaw} {t ε : ℝ}

/-- The successive midpoint smearings, followed by the original probes translated
by the full insertion time. -/
def insertionPointProbes (i : Fin 3) (ht : 0 < t) (hε : 0 < ε) (hεt : ε < t / 8)
    (N : ℕ) {k : ℕ} (f : Fin k → Probe (coordinateFieldMirror i)) :
    Fin (N + k) → Probe (coordinateFieldMirror i) :=
  Fin.append
    (fun j : Fin N => (shift (coordinate_isForwardNormal i) ht.le)^[j.val]
      (midpointProbe i ht hε hεt))
    (fun j => (shift (coordinate_isForwardNormal i) ht.le)^[N] (f j))

/-- The tuple of orbit probes lists the iterated insertion word in order. -/
theorem wordOfProbes_insertionPointProbes (i : Fin 3) (ht : 0 < t) (hε : 0 < ε)
    (hεt : ε < t / 8) (N : ℕ) {k : ℕ} (f : Fin k → Probe (coordinateFieldMirror i)) :
    wordOfProbes (insertionPointProbes i ht hε hεt N f) =
      (insertWord (coordinate_isForwardNormal i) ht.le (midpointProbe i ht hε hεt))^[N]
        (wordOfProbes f) := by
  rw [iterate_insertWord]
  simp only [wordOfProbes, insertionPointProbes, List.ofFn_fin_append, List.map_ofFn, Function.comp_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp

/-- A power of the smeared field on a probe word is the word of the corresponding orbit probes. -/
theorem smear_pow_wordOfProbes {i : Fin 3} (D : Datum μ (coordinateFieldMirror i))
    (ht : 0 < t) (hε : 0 < ε) (hεt : ε < t / 8) (N : ℕ) {k : ℕ}
    (f : Fin k → Probe (coordinateFieldMirror i)) :
    (smear D ht hε hεt ^ N) (word D (wordOfProbes f)) =
      word D (wordOfProbes (insertionPointProbes i ht hε hεt N f)) := by
  rw [smear, insertion_pow_word, ← iterate_insertWord, wordOfProbes_insertionPointProbes]

/-- Orbit probes keep their unit mass and radius at the transported centers. -/
theorem insertionPointProbes_isUnitBumpAt (i : Fin 3) (ht : 0 < t) (hε : 0 < ε)
    (hεt : ε < t / 8) (N : ℕ) {k : ℕ} (f : Fin k → Probe (coordinateFieldMirror i))
    {x : Config 2 k} {r : Fin k → ℝ} (hf : ∀ j, IsUnitBumpAt (f j).val (x j) (r j))
    (j : Fin (N + k)) :
    IsUnitBumpAt (insertionPointProbes i ht hε hεt N f j).val
      (insertionPointCenters i t N x j) (Fin.append (fun _ : Fin N => ε) r j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [insertionPointProbes, Fin.append_left, iterate_shift_val, insertionPointCenters_castAdd]
    exact (midpointProbe_isUnitBumpAt i ht hε hεt).shift (((j.val : ℝ) * t) • (Pi.single i 1 : Point 2))
  | right j =>
    simp only [insertionPointProbes, Fin.append_right, iterate_shift_val, insertionPointCenters_natAdd]
    exact (hf j).shift (((N : ℝ) * t) • (Pi.single i 1 : Point 2))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
