module

public import UniqueCFT.Entropy.Repair.Parameter

/-! Joint measurability of the cap pressure when the two lattice
radii, the swept sector and the polar coordinate vary simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {d r θ φ ρ : X → ℝ} {z : X → ℂ}

theorem aperture_family (hd : Measurable d) (hr : Measurable r) (hρ : Measurable ρ) :
    Measurable (fun x => aperture (d x) (r x) (ρ x)) := by
  unfold aperture cutCos
  apply continuous_arccos.measurable.comp
  fun_prop

theorem clock_family (hd : Measurable d) (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun x => clock (d x) (r x) (z x)) :=
  (Complex.measurable_arg.comp hz).sub (aperture_family hd hr hz.norm)

theorem past_family (hd : Measurable d) (hr : Measurable r) (hz : Measurable z) :
    MeasurableSet {p : X × ℂ |
      p.2 ∈ past (d p.1) (r p.1) (clock (d p.1) (r p.1) (z p.1)) false} := by
  have h₁ : Measurable (fun p : X × ℂ => d p.1) := hd.comp measurable_fst
  have h₂ : Measurable (fun p : X × ℂ => r p.1) := hr.comp measurable_fst
  have h₃ : Measurable (fun p : X × ℂ => ‖p.2‖) := measurable_snd.norm
  simp only [past, radial, mem_Ioo, Bool.false_eq_true, ofPred_and]
  exact ((measurableSet_lt (h₁.sub h₂) h₃).inter (measurableSet_lt h₃ (h₁.add h₂))).inter
    ((measurableSet_lt (aperture_family h₁ h₂ h₃).neg (Complex.measurable_arg.comp
      measurable_snd)).inter (measurableSet_lt (clock_family h₁ h₂ measurable_snd)
        ((clock_family hd hr hz).comp measurable_fst)))

theorem pressure_family (S : Finset Site → ℝ) (hd : Measurable d) (hr : Measurable r)
    (hz : Measurable z) : Measurable (fun x => pressure S (d x) (r x) (z x)) := by
  let A := fun x => past (d x) (r x) (clock (d x) (r x) (z x)) false
  have hh := past_family hd hr hz
  have ha (x : X) : Window (A x) :=
    ⟨((measurable_const (a := x)).prodMk measurable_id') hh, past_bounded _ _ _ _⟩
  exact Repair.measurable_pressure_family S ha hh hz

theorem angular_family (S : Finset Site → ℝ) (hd : Measurable d) (hr : Measurable r)
    (hθ : Measurable θ) (hφ : Measurable φ) :
    Measurable (fun x => angular S (d x) (r x) (θ x) (φ x)) := by
  have hc : Measurable (fun x => capRadius (d x) (r x) (π - φ x)) := by
    unfold capRadius
    fun_prop
  exact pressure_family S hd hr (measurable_orbit.comp
    (hc.prodMk (hθ.add (aperture_family hd hr hc))))

end UniqueCFT.Entropy.Sweep.ArcLoop
end
