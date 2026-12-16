module

public import UniqueCFT.Lattice.Report.Lift.FineShift
public import UniqueCFT.Lattice.Report.Lift.Interior

/-! Expand a finite record of coarse letters as a sum of fine
records. The map from pairs of cell and local offset to fine sites
is injective, so no repeated site is assigned incompatible letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Expansion

open Filter MeasureTheory QFTModel.Ising3D Response.Block
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {A : Type} [Fintype A] {i : P.menu.I} {Δ α : ℝ} {n d : ℕ} {hn : 0 < n}
    {W : Allowed P d} {Y : Allowed P (d*n)}

def site (n : ℕ) (S : Finset Site) (j : ↥S × Index n) := (Formula.offset n j.1.val j.2).val

theorem site_injective (hn : 0 < n) (S : Finset Site) : Function.Injective (site n S) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ he
  have hu : owner n (site n S (u,x)) = u.val := owner_eq hn (Formula.offset n u.val x).property
  have hv : owner n (site n S (v,y)) = v.val := owner_eq hn (Formula.offset n v.val y).property
  have hh : u = v := Subtype.ext (hu.symm.trans ((congrArg (owner n) he).trans hv))
  subst v
  exact Prod.ext rfl ((Formula.offset n u.val).injective (Subtype.ext he))

def area (n : ℕ) (S : Finset Site) := Finset.univ.image (site n S)

def letters (a : A) (S : Finset Site) (Z : ↥S → Table n A) :=
  Function.extend (site n S) (fun j => Z j.1 j.2) (fun _ => a)

def weight (S : Finset Site) (x : Site → A) (R : Table n A → Law A) (Z : ↥S → Table n A) :=
  ∏ j : ↥S, (R (Z j)).mass (x j.val)

theorem flatten (hn : 0 < n) (Q : Site → Law A) (a : A) (S : Finset Site)
    (Z : ↥S → Table n A) :
    (∏ k ∈ area n S, (Q k).mass (letters a S Z k)) =
      ∏ j : ↥S, (Law.array (fun u : Index n => Q (Formula.offset n j.val u).val)).mass (Z j) := by
  rw [area,Finset.prod_image (site_injective hn S).injOn,Fintype.prod_prod_type]
  simp only [letters,(site_injective hn S).extend_apply]
  rfl

theorem expand (hn : 0 < n) (Q : Site → Law A) (R : Table n A → Law A)
    (a : A) (S : Finset Site) (x : Site → A) :
    (∏ j ∈ S, ((Law.array (fun u : Index n => Q (Formula.offset n j u).val)).bind R).mass (x j)) =
    ∑ Z : ↥S → Table n A,
      (∏ k ∈ area n S, (Q k).mass (letters a S Z k)) * weight S x R Z := by
  let q := fun j : ↥S => Law.array (fun u : Index n => Q (Formula.offset n j.val u).val)
  rw [← Finset.prod_coe_sort]
  change (∏ j : ↥S, ∑ y, (q j).mass y * (R y).mass (x j.val)) = _
  rw [Fintype.prod_sum (fun (j : ↥S) y => (q j).mass y * (R y).mass (x j.val))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.prod_mul_distrib,flatten hn]
  rfl

theorem lattice_letter (h : W.Follows Y hn α) (hi : Y.slot = i) (a : P.menu.A)
    (j : Site) (σ : SpinConfiguration) :
    (Y.copies j).kernel σ =
      (Law.array fun u : Index n => (W.copies (Formula.offset n j u).val).kernel σ).bind
        ((P.menu.rule i).block n α P.menu.mark) := by
  have he := h a j σ
  rw [hi,Formula.update_bind] at he
  exact he.trans (Law.array_relabel (Formula.offset n j) _ _ (fun _ => rfl) _)

theorem lattice_record (h : W.Follows Y hn α) (hi : Y.slot = i)
    (a : P.menu.A) (S : Finset Site) (x : Site → P.menu.A) (σ : SpinConfiguration) :
    Instrument.likelihood Y.copies S x σ = ∑ Z : ↥S → Table n P.menu.A,
      Instrument.likelihood W.copies (area n S) (letters a S Z) σ *
        weight S x ((P.menu.rule i).block n α P.menu.mark) Z := by
  refine Eq.trans ?_ (expand hn (fun j => (W.copies j).kernel σ)
    ((P.menu.rule i).block n α P.menu.mark) a S x)
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (fun q : Law P.menu.A => q.mass (x j)) (lattice_letter h hi a j σ)

theorem continuous_weight (i : P.menu.I) (S : Finset Site)
    (x : Site → P.menu.A) (Z : ↥S → Table n P.menu.A) :
    Continuous (fun u => weight S x ((P.menu.rule i).block n u P.menu.mark) Z) := by
  refine continuous_finsetProd _ fun j _ => continuous_iff_continuousAt.mpr fun t => ?_
  exact (block_differentiable (P := P) (i := i) n t (x j.val) (Z j)).continuousAt

theorem field_record (P : Protocol ν p) (i : P.menu.I) (K : Kernel P.menu.A) (hn : 0 < n)
    (Δ α : ℝ) (a : P.menu.A) (S : Finset Site) (x : Site → P.menu.A) (X : TemperedField) :
    record (after P i K n hn Δ α) S x X = ∑ Z : ↥S → Table n P.menu.A,
      record K (area n S) (letters a S Z) (fine n hn Δ X) *
        weight S x ((P.menu.rule i).block n α P.menu.mark) Z := by
  refine Eq.trans ?_ (expand hn (fun j => K (Coupling.shift (latticePoint 1 j) (fine n hn Δ X)))
    ((P.menu.rule i).block n α P.menu.mark) a S x)
  apply Finset.prod_congr rfl
  intro j _
  have he : product K n (fine n hn Δ (Coupling.shift (latticePoint 1 j) X)) =
      Law.array (fun u : Index n =>
        K (Coupling.shift (latticePoint 1 (Formula.offset n j u).val) (fine n hn Δ X))) :=
    congrArg Law.array (funext fun u => congrArg K (fine_offset n hn Δ j u X).symm)
  rw [after,he]

end UniqueCFT.Report.Lift.Expansion
end
