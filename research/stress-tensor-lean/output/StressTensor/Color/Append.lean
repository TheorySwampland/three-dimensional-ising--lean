module

public import StressTensor.Color.Dilation

/-! Concatenating two disjoint families of colored tests. Compactness
in the open chamber leaves a strictly positive central hole for each
fixed probe, even if the probe is identically zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial

variable {n m : ℕ} {f : Fin n → RealTest} {g : Fin m → RealTest}

theorem word_append (c : Fin n → Fin 4) (d : Fin m → Fin 4)
    (f : Fin n → RealTest) (g : Fin m → RealTest) (ω : TemperedField) :
    word (Fin.append c d) (Fin.append f g) ω = word c f ω * word d g ω := by
  simp only [word, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem append_probe (hf : ∀ i, Probe (f i)) (hg : ∀ j, Probe (g j)) :
    ∀ i, Probe (Fin.append f g i) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hf i
  | right j => simpa only [Fin.append_right] using hg j

theorem append_support {U : Set (Point 2)} (hf : ∀ i, tsupport ⇑(f i) ⊆ U)
    (hg : ∀ j, tsupport ⇑(g j) ⊆ U) :
    ∀ i, tsupport ⇑(Fin.append f g i) ⊆ U := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hf i
  | right j => simpa only [Fin.append_right] using hg j

theorem append_disjoint (hf : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (hg : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j)))
    (hfg : ∀ i j, Disjoint (tsupport ⇑(f i)) (tsupport ⇑(g j))) :
    ∀ i j, i ≠ j → Disjoint (tsupport ⇑(Fin.append f g i)) (tsupport ⇑(Fin.append f g j)) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right]
  · exact hf _ _ (fun h => hij (congrArg (Fin.castAdd m) h))
  · exact hfg _ _
  · exact (hfg _ _).symm
  · exact hg _ _ (fun h => hij (congrArg (Fin.natAdd n) h))

theorem eventual_disjoint (Δ : ℝ) {f g : RealTest} (hf : Probe f) (hg : Probe g) :
    ∀ᶠ t : ℝ in atTop, Disjoint (tsupport ⇑f) (tsupport ⇑(dilate Δ t g)) := by
  obtain ⟨r, hr, ho⟩ := hf.exterior
  filter_upwards [eventual_inside Δ hg hr] with t ht
  exact Set.disjoint_left.mpr fun x hx hy => lt_asymm (show r < radius x from ho hx) (ht hy)

theorem append_windows (Δ : ℝ) (hf : ∀ i, Probe (f i)) (hg : ∀ j, Probe (g j))
    (hi : ∀ i, tsupport ⇑(f i) ⊆ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (he : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) :
    ∀ᶠ t : ℝ in atTop, let F := Fin.append f (fun j => dilate Δ t (g j))
      (∀ i, Probe (F i)) ∧ (∀ i, tsupport ⇑(F i) ⊆ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) := by
  have hs := eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => eventual_disjoint Δ (hf i) (hg j)))
  filter_upwards [hs, eventually_all.mpr (fun j => eventual_inside Δ (hg j) one_pos)] with t ht ht'
  exact ⟨append_probe hf (fun j => (hg j).dilate Δ t), append_support hi ht',
    append_disjoint hd (fun i j hij => dilate_disjoint Δ t (hg i) (hg j) (he i j hij)) ht⟩

end StressTensor.Cone
end
