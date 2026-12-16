module

public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Arc.Parity
public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Projection.Erase

/-! Changing to the transported density preserves spin and inversion
symmetry and centering. Inversion exchanges opposite fine sites, so
the antisymmetric difference is odd in the site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]
    {φ ψ : Y → Y} {R : Module.End B (Local B Y)} {ℓ : Local B Y →ₗ[B] B}
    {V I : Local B Y}

theorem Represents.sub [Fintype Y] {a : Y} {w : Radial.Weight}
    {q : B ⊗[ℝ] ↥(Radial.Space Y)} (hV : Represents w a V q) (hI : Represents w a I q) :
    BracketZero w a (V - I) := by
  intro l
  obtain ⟨r,C,hr,hf,h⟩ := hV l
  obtain ⟨s,D,hs,hg,e⟩ := hI l
  have hw : w.value^2 * max r s < 1 := by
    rcases le_total r s with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have hh := max_lt hf.lt hg.lt
  have hf' := hf.weaken (le_max_left _ _) hh
  have hg' := hg.weaken (le_max_right _ _) hh
  rw [map_sub,Submodule.coe_sub]
  refine ⟨_,C + |(-1:ℝ)| * D,hw,?_,?_⟩
  · rw [sub_eq_add_neg,← neg_one_smul ℝ (coefficient l I).val]
    exact hf'.add (hg'.smul (-1))
  rw [Projection.bracket_sub a hf hg hr hs,h,e,sub_self]

theorem cell_neg {n : ℕ} (hn : Odd n) {s : Site} (hs : s ∈ Seam.cell n 0) :
    -s ∈ Seam.cell n 0 := by
  obtain ⟨k,rfl⟩ := hn
  refine Seam.mem_cell.mpr fun i => ?_
  have hi := Seam.mem_cell.mp hs i
  simp only [smul_zero,sub_zero,Pi.neg_apply] at hi ⊢
  omega

theorem cell_neg_sum {n : ℕ} (hn : Odd n) {E : Type} [AddCommMonoid E] (g : Site → E) :
    (∑ s ∈ Seam.cell n 0, g (-s)) = ∑ s ∈ Seam.cell n 0, g s :=
  Finset.sum_nbij' (fun s => -s) (fun s => -s) (fun _ => cell_neg hn)
    (fun _ => cell_neg hn) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

theorem site_mean (hℓ : ∀ X, ℓ (R X) = ℓ X)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (hV : ℓ V = 0) (s : Site) :
    ℓ (R (shiftA B Y s V)) = 0 := by rw [hℓ,ht,hV]

theorem site_spin (hR : ∀ X, (tableSpin φ).baseChange B (R X) =
    R ((tableSpin φ).baseChange B X)) (hV : (tableSpin φ).baseChange B V = V) (s : Site) :
    (tableSpin φ).baseChange B (R (shiftA B Y s V)) = R (shiftA B Y s V) := by
  rw [hR,spin_shift,hV]

theorem site_invert (hR : ∀ X, (tableInvert ψ).baseChange B (R X) =
    R ((tableInvert ψ).baseChange B X)) (hV : (tableInvert ψ).baseChange B V = V) (s : Site) :
    (tableInvert ψ).baseChange B (R (shiftA B Y s V)) = R (shiftA B Y (-s) V) := by
  rw [hR,invert_shift,hV]

theorem site_gap_invert (hR : ∀ X, (tableInvert ψ).baseChange B (R X) =
    R ((tableInvert ψ).baseChange B X)) (hV : (tableInvert ψ).baseChange B V = V) (s : Site) :
    (tableInvert ψ).baseChange B (R (shiftA B Y s V) - R (shiftA B Y (-s) V)) =
      -(R (shiftA B Y s V) - R (shiftA B Y (-s) V)) := by
  rw [map_sub,site_invert hR hV,site_invert hR hV,neg_neg,neg_sub]

theorem transport_mean (n : ℕ) (hℓ : ∀ X, ℓ (R X) = ℓ X)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (hV : ℓ V = 0) (hI : ℓ I = 0) :
    ℓ (transported n R V I - V) = 0 := by
  simp only [transported,map_sub,map_add,hℓ,map_sum,ht,hV,hI,Finset.sum_const_zero,
    add_zero,sub_zero]

theorem transport_spin (n : ℕ) (hR : ∀ X, (tableSpin φ).baseChange B (R X) =
    R ((tableSpin φ).baseChange B X)) (hV : (tableSpin φ).baseChange B V = V)
    (hI : (tableSpin φ).baseChange B I = I) :
    (tableSpin φ).baseChange B (transported n R V I - V) = transported n R V I - V := by
  rw [transported,map_sub,map_add,hR,map_sum]
  simp only [spin_shift,hV,hI]

theorem transport_invert {n : ℕ} (hn : Odd n) (hR : ∀ X, (tableInvert ψ).baseChange B (R X) =
    R ((tableInvert ψ).baseChange B X)) (hV : (tableInvert ψ).baseChange B V = V)
    (hI : (tableInvert ψ).baseChange B I = I) :
    (tableInvert ψ).baseChange B (transported n R V I - V) = transported n R V I - V := by
  rw [transported,map_sub,map_add,hR,map_sum]
  simp only [invert_shift,hV,hI]
  rw [cell_neg_sum hn (fun s => shiftA B Y s V)]

end UniqueCFT.Report.Arc
end
