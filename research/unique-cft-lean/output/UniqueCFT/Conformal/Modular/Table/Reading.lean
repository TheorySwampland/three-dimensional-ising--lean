module

public import UniqueCFT.Conformal.Modular.Table.Cocycle
public import UniqueCFT.Conformal.Modular.Table.Exhaustion

/-! Simultaneously chosen diagonal spectra. The measured defects are
independent of the interior and exterior vectors subsequently tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open MeasureTheory Filter Geometry.Wedge Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X : VonNeumannAlgebra H}

/-- A concrete diagonalization for one finite factor. -/
structure Reading (Ω : H) (M : VonNeumannAlgebra H) where
  n : ℕ
  spec : Spectrum M (Fin n)
  diagonal : spec.Diagonal Ω

def reading (Ω : H) {M : VonNeumannAlgebra H} (h : Factor M) : Reading Ω M :=
  let e := h.exists_diagonal Ω
  ⟨e.choose, e.choose_spec.choose, e.choose_spec.choose_spec⟩

namespace Exhaustion

variable (e : Exhaustion Ω P Q X) (hΩ : ‖Ω‖ = 1)

def lowerLeft (n : ℕ) := reading Ω (e.small.factor n)

def upperLeft (n : ℕ) := reading Ω (e.large n)

def lowerRight (n : ℕ) : Reading Ω (join (e.p n) (e.x n)) :=
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  reading Ω ((e.small.factor n).join_factor (e.probe.factor n)
    ((e.separated n).mono (e.nested n) le_rfl))

def upperRight (n : ℕ) : Reading Ω (join (e.q n) (e.x n)) :=
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  reading Ω ((e.large n).join_factor (e.probe.factor n) (e.separated n))

/-- Distance between the pair of finite cocycles on the vacuum. -/
def defect (n : ℕ) (t : ℝ) :=
  dist ((e.upperLeft n).spec.ratio (e.upperRight hΩ n).spec Ω t)
    ((e.lowerLeft n).spec.ratio (e.lowerRight hΩ n).spec Ω t)

theorem measurable (n : ℕ) : Measurable (fun t => Entropy.Cocycle.weight t *
    ENNReal.ofReal (e.defect hΩ n t) ^ 2) :=
  Spectrum.defect_measurable _ _ _ _ _

theorem cost (n : ℕ) :
    (∫⁻ t, Entropy.Cocycle.weight t * ENNReal.ofReal (e.defect hΩ n t) ^ 2) ≤
      ENNReal.ofReal (e.gain n) :=
  Spectrum.weighted hΩ (e.nested n) (e.large n) (e.probe.factor n) (e.small.factor n)
    (e.separated n) (e.upperLeft n).diagonal (e.upperRight hΩ n).diagonal
    (e.lowerLeft n).diagonal (e.lowerRight hΩ n).diagonal

theorem witness (n : ℕ) (t : ℝ) {A B E : H →L[ℂ] H}
    (hA : A ∈ e.p n) (hB : B ∈ e.p n) (hE : E ∈ (join Q X).commutant)
    {K : ℝ} (hK : ‖A‖ + ‖E‖ ≤ K) :
    Nonempty (Corner.Witness Ω ((e.upperRight hΩ n).spec.action Ω t B Ω)
      ((e.lowerRight hΩ n).spec.action Ω t A Ω) (E Ω)
      (dist ((e.upperLeft n).spec.action Ω t B Ω) ((e.lowerLeft n).spec.action Ω t A Ω))
      K (e.defect hΩ n t)) :=
  ⟨Spectrum.witness (hR := (e.upperLeft n).diagonal) (hT := (e.upperRight hΩ n).diagonal)
    (L := (e.lowerLeft n).spec) (D := (e.lowerRight hΩ n).spec)
    (e.nested n) hA (e.nested n hB) (anti (join_mono (e.subset n) (e.probe.subset n)) hE)
    t K hK⟩

end Exhaustion
end UniqueCFT.Modular.Table
end
