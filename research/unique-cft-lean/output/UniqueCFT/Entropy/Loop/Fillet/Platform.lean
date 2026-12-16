module

public import UniqueCFT.Entropy.Loop.TorqueSlice
public import UniqueCFT.Entropy.TubeRegion

/-! Top-edge pressures on a finite horizontal platform. The same
rectangle is used on the two sides of each observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory TwoSided

def platform (l d : ℝ) := {z : ℂ | z.im < 0 ∨ (-l < z.re ∧ z.re < 0 ∧ z.im < d)}

def W (l q h : ℝ) := {z : ℂ | -l < z.re ∧ z.re < q ∧ |z.im| < h}

def P (S : Finset Site → ℝ) (l q h d x : ℝ) :=
  cutPressure S (W l q h) (platform l d) (Complex.mk x d)

variable {S : Finset Site → ℝ} {M : ℝ}
    {X : Type*} [MeasurableSpace X] {L D U : X → ℝ}

theorem window_W (l q h : ℝ) : Window (W l q h) := by
  have he : W l q h = strip h (-l) q := by
    ext z
    simp only [W,mem_ofPred_eq,mem_strip]
    tauto
  rw [he]
  exact window_strip _ _ _

theorem measurable_platform (l d : ℝ) : MeasurableSet (platform l d) :=
  (measurableSet_lt Complex.measurable_im measurable_const).union
    ((measurableSet_lt measurable_const Complex.measurable_re).inter
      ((measurableSet_lt Complex.measurable_re measurable_const).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

theorem measurable_platform_family (hl : Measurable L) (hd : Measurable D) :
    MeasurableSet {p : X × ℂ | p.2 ∈ platform (L p.1) (D p.1)} := by
  have hx := Complex.measurable_re.comp (measurable_snd : Measurable (Prod.snd : X × ℂ → ℂ))
  have hy := Complex.measurable_im.comp (measurable_snd : Measurable (Prod.snd : X × ℂ → ℂ))
  exact (measurableSet_lt hy measurable_const).union
    ((measurableSet_lt (hl.comp measurable_fst).neg hx).inter
      ((measurableSet_lt hx measurable_const).inter
        (measurableSet_lt hy (hd.comp measurable_fst))))

theorem measurable_P (S : Finset Site → ℝ) (l q h : ℝ) (hd : Measurable D)
    (hu : Measurable U) : Measurable (fun x => P S l q h (D x) (U x)) := by
  have he := measurable_cutPressure S (window_W l q h) (D := fun z => platform l z.im)
    (measurable_platform_family measurable_const Complex.measurable_im)
  exact he.comp (Complex.measurableEquivRealProd.symm.measurable.comp (hu.prodMk hd))

theorem P_bound (hm : SiteBound S M) (l q h d x : ℝ) :
    |P S l q h d x| ≤ M := cutPressure_bound hm _ _ _

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
