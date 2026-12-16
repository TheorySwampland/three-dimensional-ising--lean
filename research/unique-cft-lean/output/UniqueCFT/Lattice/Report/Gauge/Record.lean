module

public import UniqueCFT.Lattice.Report.Gauge.Pairing
public import UniqueCFT.Lattice.Report.Restart.Letter
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A mixed record uses a different allowed system at each site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

abbrev Tags (P : Protocol ν p) (D : ℕ) := Site → Allowed P D

def atom (W : Allowed P D) (z : Site) (b : P.menu.A) : Reading :=
  fun σ => ((W.copies z).kernel σ).mass b

def record (K : Tags P D) (x : Site → P.menu.A) (I : Finset Site) : Reading :=
  factors I (fun z => atom (K z) z (x z))

abbrev region (D : ℕ) (I : Finset Site) := I.biUnion (cell D)

theorem region_mono (D : ℕ) (h : I ⊆ J) : region D I ⊆ region D J := by
  intro x hx
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,h hi,he⟩

theorem region_cell (D : ℕ) (h : z ∈ I) : cell D z ⊆ region D I :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨z,h,hx⟩

theorem region_away (D : ℕ) (h : z ∉ I) : Disjoint (region D I) (cell D z) := by
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp hx
  exact h ((cell_unique ht he) ▸ hi)

theorem region_disjoint (D : ℕ) (h : Disjoint I J) : Disjoint (region D I) (region D J) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (region_away D (h := fun ht =>
    Finset.disjoint_left.mp h ht hi)) hx he

theorem atom_positive (W : Allowed P D) (z : Site) (b : P.menu.A) :
    Positive (cell D z) (atom W z b) :=
  ⟨W.admissible.locality z b,fun _ => Law.positive _ _⟩

theorem atom_inner (W : Allowed P D) (hr : P.R ≤ r) (z : Site) (b : P.menu.A) :
    SpinLocal (inner D z r) (atom W z b) := by
  have := W.pos
  apply ((W.copies z).locality b).mono
  intro j hj
  exact mem_translate.mpr (Annulus.core_mono (by positivity)
    ((P.menu.extent W.slot).2.trans hr) (mem_translate.mp hj))

theorem atom_lower (W : Allowed P D) (z : Site) (b : P.menu.A) (σ : SpinConfiguration) :
    P.menu.floor / 2 ≤ atom W z b σ := W.lower _ _

theorem atom_upper (W : Allowed P D) (z : Site) (b : P.menu.A) (σ : SpinConfiguration) :
    atom W z b σ ≤ 1 := Law.le_one _ _

theorem record_positive (K : Tags P D) (x : Site → P.menu.A) (I : Finset Site) :
    Positive (region D I) (record K x I) :=
  ⟨factors_local (I := I) (K := fun z => atom (K z) z (x z))
    (fun _ _ => (atom_positive _ _ _).support),
    fun σ => Finset.prod_pos fun z _ => (atom_positive (K z) z (x z)).pos σ⟩

theorem record_const (W : Allowed P D) (x : Site → P.menu.A) (I : Finset Site) :
    record (fun _ => W) x I = Instrument.likelihood W.copies I x := rfl

theorem record_sdiff (K : Tags P D) (x : Site → P.menu.A) (h : I ⊆ J) (σ : SpinConfiguration) :
    record K x (J \ I) σ * record K x I σ = record K x J σ :=
  Finset.prod_sdiff h

theorem record_erase (K : Tags P D) (x : Site → P.menu.A) (h : z ∈ I) (σ : SpinConfiguration) :
    record K x (I.erase z) σ * atom (K z) z (x z) σ = record K x I σ :=
  Finset.prod_erase_mul I (fun i => atom (K i) i (x i) σ) h

theorem record_congr {K L : Tags P D} (x : Site → P.menu.A) (h : ∀ z ∈ I, K z = L z) :
    record K x I = record L x I := by
  funext σ
  exact Finset.prod_congr rfl fun z hz => congrArg (fun W => atom W z (x z) σ) (h z hz)

end UniqueCFT.Report.Gauge
end
