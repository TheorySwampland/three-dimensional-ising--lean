module

public import UniqueCFT.Lattice.Report.HiddenCut

/-! Freeze the whole surrounding layer. The reference marginal ignores
every label outside the inner set, including labels attached to the
already frozen layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory Mixing Seam
open Entropy (Pattern cylinder)
open Collar (pin)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)
    {U S J K : Finset Site} {i : Site} {u v : H.Mask} {b c : Site → P.menu.A}

theorem fix_away (hi : i ∉ S) (b : Site → P.menu.A) (u : H.Mask) (z : H.State i) :
    H.evidence S b (H.fix u i z) = H.evidence S b u :=
  H.evidence_congr fun j hj => ⟨rfl,Function.update_of_ne (by rintro rfl; exact hi hj) _ _⟩

theorem reference (h : Wall U S) (hj : U ∪ S ⊆ J) (hJ : i ∈ J)
    (hi : i ∈ U) (hu : u i = none) (z : H.State i)
    {w : Pattern (S.biUnion (cell D))} {d : ℝ}
    (hpin : H.evidence S b u = fun σ => d * pin w σ) :
    let read := fun f => recordPrediction ν.val (U.biUnion (cell D))
      (S.biUnion (cell D)) f (extendSpin _ w)
    (H.kernel b u hJ hu).mass z =
      read (H.evidence U b (H.fix u i z)) / read (H.evidence U b u) := by
  have hs := Finset.disjoint_left.mp h.apart hi
  have ho : i ∉ J \ (U ∪ S) := fun hh =>
    (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_left _ hi)
  have he := (H.fix_away hs b u z).trans hpin
  have hp := H.mass_pos J b u
  rw [H.separate_mass h hj b u hpin] at hp
  rw [H.kernel_mass b u hJ hu, H.separate_mass h hj b (H.fix u i z) he,
    H.separate_mass h hj b u hpin, H.fix_away ho b u z,
    mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]

theorem reference_eq (h : Wall U S) (hj : U ∪ S ⊆ J) (hk : U ∪ S ⊆ K)
    (hJ : i ∈ J) (hK : i ∈ K) (hi : i ∈ U) (hu : u i = none) (hv : v i = none)
    (hp : H.Pinned S u) (hs : ∀ j ∈ S, u j = v j) (hc : H.Common U b c u v) :
    H.kernel b u hJ hu = H.kernel c v hK hv := by
  obtain ⟨w,hw⟩ := H.wall_pin hp
  obtain ⟨d,hd⟩ := hw b
  obtain ⟨e,he⟩ := hw c
  have he' := (H.evidence_congr (U := S) (b := c) (c := c) (u := v) (v := u)
    (fun j h => ⟨rfl,(hs j h).symm⟩)).trans he
  ext z
  have hf : H.Common U b c (H.fix u i z) (H.fix v i z) := by
    intro j hj
    refine ⟨(hc j hj).1,?_⟩
    by_cases heq : j = i
    · subst j; simp [fix]
    · simp only [fix, Function.update_of_ne heq, (hc j hj).2]
  rw [H.reference h hj hJ hi hu z hd,H.reference h hk hK hi hv z he',
    H.evidence_congr hc,H.evidence_congr hf]

end UniqueCFT.Report.Hidden
end
