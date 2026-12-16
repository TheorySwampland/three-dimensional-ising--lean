module

public import UniqueCFT.Lattice.Report.CenterTest
public import UniqueCFT.Lattice.Report.Version
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A field of finite letters on coarse cells. The rings accept arbitrary
choices of the admissible instrument at different cells. Every actual
finite exterior conditioning can be split into a common near likelihood
and an arbitrary far likelihood, with the target temporarily reported. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open Mixing MeasureTheory QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero)
open scoped Classical

variable {ν : CriticalState} {D : ℕ} {a r ε : ℝ}
    {A : Type*} [Fintype A] {K : Site → Instrument A} {J s t : Finset Site} {i : Site}

/-- Every possible one-cell observation has a certified local comparison. -/
def Admissible (ν : CriticalState) (a r : ℝ) (D : ℕ) (ε : ℝ)
    (K : Site → Instrument A) : Prop :=
  ∀ z b, CellFactor ν a r D z (fun σ => ((K z).kernel σ).mass b) ε

theorem Admissible.locality (h : Admissible ν a r D ε K) (z : Site) (b : A) :
    SpinLocal (cell D z) (fun σ => ((K z).kernel σ).mass b) := (h z b).locality

theorem Admissible.likelihood (h : Admissible ν a r D ε K) (s : Finset Site) (x : Site → A) :
    SpinLocal (s.biUnion (cell D)) (Instrument.likelihood K s x) :=
  factors_local (S := cell D) (K := fun i σ => ((K i).kernel σ).mass (x i))
    (fun i _ => h.locality i (x i))

theorem outside_union (s t J : Finset Site) (D : ℕ) :
    ∀ j ∈ (s \ J).biUnion (cell D) ∪ (t \ J).biUnion (cell D),
      j ∉ J.biUnion (cell D) := by
  have ho (s : Finset Site) (j) (hj : j ∈ (s \ J).biUnion (cell D))
      (h : j ∈ J.biUnion (cell D)) : False := by
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨y, hy, hjy⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_sdiff.mp hx).2 ((cell_unique hjy hjx) ▸ hy)
  exact fun j hj hh => (Finset.mem_union.mp hj).elim
    (fun h => ho s j h hh) (fun h => ho t j h hh)

/-- Insert the reference output at the target. The reported side of a
pairing is now a full box. The remaining likelihood lives outside it. -/
theorem split_likelihood (K : Site → Instrument A)
    (hi : i ∈ J) (hs : i ∉ s) (hJ : J.erase i ⊆ s)
    (x w : Site → A) (hw : ∀ j ∈ J.erase i, x j = w j) :
    (fun σ => likelihood K (s \ J) x σ *
        factors J (fun j σ => ((K j).kernel σ).mass (w j)) σ) =
      fun σ => likelihood K s x σ * ((K i).kernel σ).mass (w i) := by
  have hd : s \ J.erase i = s \ J := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hs]
    simp [h]
  funext σ
  unfold likelihood factors
  have he : ∏ j ∈ J.erase i, ((K j).kernel σ).mass (w j) =
      ∏ j ∈ J.erase i, ((K j).kernel σ).mass (x j) :=
    Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass (hw j hj).symm
  rw [← Finset.prod_erase_mul J _ hi, he, ← mul_assoc, ← hd, Finset.prod_sdiff hJ]

theorem split_compatible (K : Site → Instrument A) {n : ℕ}
    (hs : i ∉ s) (hJ : (around i n).erase i ⊆ s)
    (x y : Site → A) (c : A)
    (hw : ∀ j ∈ (around i n).erase i, x j = y j) :
    (fun σ => likelihood K (s \ around i n) x σ *
        factors (around i n) (fun j σ => ((K j).kernel σ).mass (Function.update y i c j)) σ) =
      fun σ => likelihood K s x σ * ((K i).kernel σ).mass c := by
  have hi : i ∈ around i n := mem_around.mpr (by
    rw [sub_self, latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _)
  have he (j) (hj : j ∈ (around i n).erase i) : x j = Function.update y i c j :=
    (hw j hj).trans (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
  simpa only [Function.update_self] using split_likelihood K hi hs hJ x _ he

theorem augmented_pos (K : Site → Instrument A) (ν : CriticalState)
    (s : Finset Site) (x : Site → A) (i : Site) (c : A) :
    0 < ∫ σ, likelihood K s x σ * ((K i).kernel σ).mass c ∂ν.val.toMeasure :=
  (div_pos_iff_of_pos_right (likelihood_integral_pos K ν.val s x)).mp
    ((conditioned K ν.val s x (K i)).positive c)

end UniqueCFT.Report.Instrument
end
