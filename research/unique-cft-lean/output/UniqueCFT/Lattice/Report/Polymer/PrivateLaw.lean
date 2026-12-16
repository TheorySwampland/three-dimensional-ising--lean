module

public import UniqueCFT.Lattice.Report.Polymer.Signal

/-! Summing the hidden spin pattern and the private table independently
in each block recovers the fine likelihood, including observations on
arbitrary parts of a block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Frame

open QFTModel.Ising3D Filter MeasureTheory Mixing
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern readPattern)
open Instrument (likelihood)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {U T : Finset Site} (F : Frame D s)

theorem owner_product (hn : 0 < n) (h : ∀ i ∈ T, owner n i ∈ U) (g : Site → ℝ) :
    (∏ j ∈ U, ∏ i : ↥(cell n j), if i.val ∈ T then g i.val else 1) = ∏ i ∈ T, g i := by
  let f (i : Site) := if i ∈ T then g i else 1
  have hs : T ⊆ U.biUnion (cell n) :=
    fun i hi => Finset.mem_biUnion.mpr ⟨_,h i hi,owner_mem hn i⟩
  have hd : Set.PairwiseDisjoint (↑U) (cell n) := by
    intro j _ k _ h
    exact Finset.disjoint_left.mpr fun _ hx hy => h (Seam.cell_unique hx hy)
  refine Eq.trans (Finset.prod_congr rfl (fun j _ => Finset.prod_coe_sort (cell n j) f)) ?_
  rw [← Finset.prod_biUnion hd]
  exact (Finset.prod_subset hs (fun i _ hi => show f i = 1 from ite_eq_right hi)).symm.trans
    (Finset.prod_congr rfl fun i hi => ite_eq_left hi)

theorem reader_mem (D : Radial.Step P n w a) {j i : Site} (hi : i ∈ cell n j)
    (x : Cells P.menu.A s n) : reader D s i (x (owner n i)) = (x j).2 ⟨i,hi⟩ := by
  have he := owner_eq D.positive hi
  subst j
  rfl

def finePoint (j : Site) (x : Cell P.menu.A s n j) (σ : SpinConfiguration) : ℝ :=
  (F.system.coins j x.1).mass x.2 * Collar.pin x.1 σ

def fineMass (U : Finset Site) (x : Cells P.menu.A s n) :=
  ∫ σ, ∏ j ∈ U, F.finePoint j (x j) σ ∂ν.val.toMeasure

theorem finePoint_local (U : Finset Site) (x : Cells P.menu.A s n) :
    SpinLocal (U.biUnion (cell (s*n))) (fun σ => ∏ j ∈ U, F.finePoint j (x j) σ) := by
  intro σ τ he
  exact Finset.prod_congr rfl fun j hj => congrArg (_ * ·) (Collar.pin_local (x j).1 σ τ
    (fun i hi => he i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)))

theorem finePoint_factor (j : Site) (σ : SpinConfiguration) (g : Site → P.menu.A → ℝ) :
    (∑ x : Cell P.menu.A s n j, F.finePoint j x σ *
      ∏ i : ↥(cell n j), g i.val (x.2 i)) =
    ∏ i : ↥(cell n j), ((F.W.copies i.val).kernel σ).mean (g i.val) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (readPattern (cell (s*n) j) σ)]
  · simp only [finePoint,Collar.pin,ite_true,mul_one]
    have he : F.system.coins j (readPattern (cell (s*n) j) σ) =
        (F.W.array (cell n j)).kernel σ := (F.W.cell_array_eq F.odd j σ).symm
    rw [he]
    exact Law.array_factor (fun i : ↥(cell n j) => (F.W.copies i.val).kernel σ)
      (fun i => g i.val)
  · intro y _ hy
    simp [finePoint,Collar.pin,Ne.symm hy]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem finePoint_product (σ : SpinConfiguration) (g : Site → P.menu.A → ℝ) :
    (∑ z : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) z
      (∏ j ∈ U, F.finePoint j (x j) σ) *
      ∏ j ∈ U, ∏ i : ↥(cell n j), g i.val ((x j).2 i)) =
    ∏ j ∈ U, ∏ i : ↥(cell n j), ((F.W.copies i.val).kernel σ).mean (g i.val) := by
  let f := fun (j : ↥U) (x : Cell P.menu.A s n j.val) =>
    F.finePoint j.val x σ * ∏ i : ↥(cell n j.val), g i.val (x.2 i)
  refine Eq.trans ?_ ((Fintype.prod_sum f).symm.trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    let x := fill (initial a s n) z
    change (∏ j ∈ U, F.finePoint j (x j) σ) *
      (∏ j ∈ U, ∏ i : ↥(cell n j), g i.val ((x j).2 i)) = _
    rw [← Finset.prod_mul_distrib,← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [x,fill_mem _ _ j.property,f]
  · rw [← Finset.prod_coe_sort U (fun j =>
      ∏ i : ↥(cell n j), ((F.W.copies i.val).kernel σ).mean (g i.val))]
    exact Finset.prod_congr rfl fun j _ => F.finePoint_factor j.val σ g

theorem finePoint_test (T : Finset Site) (h : ∀ i ∈ T, owner n i ∈ U)
    (σ : SpinConfiguration) (g : Site → P.menu.A → ℝ) :
    (∑ z : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) z
      (∏ j ∈ U, F.finePoint j (x j) σ) *
      ∏ i ∈ T, g i (reader D s i (x (owner n i)))) =
    ∏ i ∈ T, ((F.W.copies i).kernel σ).mean (g i) := by
  let k := fun i y => if i ∈ T then g i y else 1
  refine Eq.trans ?_ ((F.finePoint_product (U := U) σ k).trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    let x := fill (initial a s n) z
    refine congrArg ((∏ j ∈ U, F.finePoint j (x j) σ) * ·) ?_
    rw [← owner_product D.positive h (fun i => g i (reader D s i (x (owner n i))))]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by
      simp only [k,reader_mem D i.property]
      rfl
  · rw [← owner_product D.positive h (fun i => ((F.W.copies i).kernel σ).mean (g i))]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by
      by_cases hi : i.val ∈ T <;> simp [k,hi]

theorem private_test (T : Finset Site) (h : ∀ i ∈ T, owner n i ∈ U)
    (g : Site → P.menu.A → ℝ) :
    (∑ z : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) z
      F.fineMass U x * ∏ i ∈ T, g i (reader D s i (x (owner n i)))) =
    ∫ σ, ∏ i ∈ T, ((F.W.copies i).kernel σ).mean (g i) ∂ν.val.toMeasure := by
  let X := fun z : Patch (Cell P.menu.A s n) U => fill (initial a s n) z
  let K := fun z σ => ∏ j ∈ U, F.finePoint j (X z j) σ
  let c := fun z => ∏ i ∈ T, g i (reader D s i (X z (owner n i)))
  have hi : ∀ z, Integrable (fun σ => K z σ * c z) ν.val.toMeasure :=
    fun z => ((F.finePoint_local U (X z)).integrable ν.val).mul_const _
  refine Eq.trans ?_ ((integral_finsetSum Finset.univ (fun z _ => hi z)).symm.trans ?_)
  · exact Finset.sum_congr rfl fun z _ => (integral_mul_const (c z) (K z)).symm
  exact integral_congr_ae (ae_of_all _ fun σ => F.finePoint_test T h σ g)

theorem private_law (T : Finset Site) (h : ∀ i ∈ T, owner n i ∈ U)
    (b : Site → P.menu.A) :
    (∑ z : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) z
      F.fineMass U x * (if ∀ i ∈ T, reader D s i (x (owner n i)) = b i then 1 else 0)) =
    ∫ σ, likelihood F.W.copies T b σ ∂ν.val.toMeasure := by
  let g := fun i (y : P.menu.A) => if y = b i then (1:ℝ) else 0
  refine Eq.trans ?_ ((F.private_test T h g).trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [g,Finset.prod_ite_zero,Finset.prod_const_one]
  refine integral_congr_ae (ae_of_all _ fun σ => Finset.prod_congr rfl fun i _ => ?_)
  simp [g,Law.mean]

end UniqueCFT.Report.Polymer.Frame
end

