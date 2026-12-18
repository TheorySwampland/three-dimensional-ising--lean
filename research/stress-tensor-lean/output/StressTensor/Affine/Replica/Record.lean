module

public import StressTensor.Affine.Shell.Basic
public import StressTensor.Affine.Signal
public import UniqueCFT.Lattice.Observation.SignalGridScale

/-! A finite ambient record of the infinite critical state supports all
predictors, including the common terminal shells. Color separation only
uses the support radius and an identity against remote observables. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Entropy (Pattern readPattern)
open UniqueCFT.Transfer (atom record integral_record)
open UniqueCFT.Observation.Signal
open UniqueCFT.Report.Response (spin_local)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)

/-- A predictor for site x at resolution s need not be centered at x.
Its dependence and its exterior test identity have radius at most 2s. -/
structure LocalPrediction (ν : CriticalState) (E : Finset Site) (s : ℕ) (x : Site)
    (P : SpinConfiguration → ℝ) : Prop where
  localizes : ∃ W ⊆ E, SpinLocal W P ∧ ∀ y ∈ W, latticeRadius (y - x) ≤ 2*s
  predicts : ∀ W : Finset Site, ∀ G : SpinConfiguration → ℝ,
    (∀ y ∈ W, 2*s ≤ latticeRadius (y - x)) → SpinLocal W G →
    (∫ σ, P σ * G σ ∂ν.val.toMeasure) = ∫ σ, spinValue σ x * G σ ∂ν.val.toMeasure

variable {E D : Finset Site} {ν : CriticalState} {s t : ℕ} {x : Site}
    {P : SpinConfiguration → ℝ} {i : ↥D}

theorem LocalPrediction.mono (h : LocalPrediction ν E s x P) (hle : s ≤ t) :
    LocalPrediction ν E t x P := by
  obtain ⟨W, hW, hP, hB⟩ := h.localizes
  exact ⟨⟨W, hW, hP, fun y hy => (hB y hy).trans (Nat.mul_le_mul_left _ hle)⟩,
    fun V G hV => h.predicts V G (fun y hy => (Nat.mul_le_mul_left _ hle).trans (hV y hy))⟩

theorem local_spin (ν : CriticalState) (hx : x ∈ E) :
    LocalPrediction ν E 0 x (fun σ => spinValue σ x) := by
  refine ⟨⟨{x}, Finset.singleton_subset_iff.mpr hx, spin_local x, ?_⟩, fun _ _ _ _ => rfl⟩
  intro y hy
  rw [Finset.mem_singleton.mp hy, sub_self, latticeRadius_eq_zero.mpr rfl]

def outside (E : Finset Site) (s : ℕ) (U : Finset ↥D) : Finset Site :=
  E.filter fun y => ∀ j ∈ U, 2*s ≤ latticeRadius (y - j.val)

def exterior (E : Finset Site) (s : ℕ) (U : Finset ↥D) (ω : Pattern E) : Pattern E :=
  fun y => if y.val ∈ outside E s U then ω y else false

theorem LocalPrediction.on_exterior (h : LocalPrediction ν E s i.val P)
    (hD : D ⊆ E) {U : Finset ↥D} (hi : i ∈ U) :
    Predicts (atom ν E) (record (fun σ => spinValue σ i.val)) (record P)
      (exterior E s U) := by
  intro G hG
  let H (σ : SpinConfiguration) := G (readPattern E σ)
  have hH : SpinLocal (outside E s U) H := by
    intro σ τ he
    apply hG
    funext y
    unfold exterior
    split
    · next hy => exact he _ hy
    · rfl
  have hpred := h.predicts (outside E s U) H (fun y hy => (Finset.mem_filter.mp hy).2 i hi) hH
  have hs : SpinLocal E (fun σ => spinValue σ i.val) :=
    (spin_local _).mono (Finset.singleton_subset_iff.mpr (hD i.property))
  obtain ⟨W, hW, hP, _⟩ := h.localizes
  have hr (σ : SpinConfiguration) : record P (readPattern E σ) = P σ := (hP.mono hW).factor σ
  have hr' (σ : SpinConfiguration) :
      record (fun τ => spinValue τ i.val) (readPattern E σ) = spinValue σ i.val := hs.factor σ
  simp only [mul_assoc]
  rw [← integral_record ν E (fun ω => G ω * record (fun σ => spinValue σ i.val) ω),
    ← integral_record ν E (fun ω => G ω * record P ω)]
  simp only [hr, hr']
  simpa only [H, mul_comm] using hpred.symm

theorem LocalPrediction.remote (h : LocalPrediction ν E s i.val P)
    {U : Finset ↥D} (hsep : ∀ j ∈ U, 4*s ≤ latticeRadius (j.val - i.val))
    {ω τ : Pattern E} (he : exterior E s U ω = exterior E s U τ) :
    record P ω = record P τ := by
  obtain ⟨W, hW, hP, hB⟩ := h.localizes
  apply hP
  intro y hy
  have hout : y ∈ outside E s U := by
    refine Finset.mem_filter.mpr ⟨hW hy, ?_⟩
    intro j hj
    have h₁ := (hsep j hj).trans (radius_triangle j.val y i.val)
    rw [radius_symm j.val y] at h₁
    have h₂ := hB y hy
    omega
  simpa only [extendSpin, dite_eq_left (hW hy), exterior, ite_eq_left hout] using
    congrFun he ⟨y, hW hy⟩

abbrev grid (D : Finset Site) (s : ℕ) :=
  GridColor.coloring (fun i : ↥D => i.val) (4*s)

def predictor_step {X Y : ↥D → SpinConfiguration → ℝ} {V x r : ℝ}
    (hD : D ⊆ E) (hs : 0 < s)
    (hX : ∀ i, LocalPrediction ν E s i.val (X i))
    (hY : ∀ i, LocalPrediction ν E s i.val (Y i))
    (hsize : (s : ℝ)^3 ≤ V * x^3)
    (hx : ∀ i σ, |X i σ| ≤ r) (hy : ∀ i σ, |Y i σ| ≤ r) :
    PredictorStep (atom ν E) (fun i : ↥D => record (fun σ => spinValue σ i.val))
      (fun i => record (X i)) (fun i => record (Y i)) GridColor.Color
      ↥(GridColor.blocks (fun i : ↥D => i.val) (4*s)) (Pattern E) V 8 x r where
  coloring := grid D s
  record c b := exterior E s ((grid D s).sites c b)
  before _ _ i hi := (hX i).on_exterior hD hi
  after _ _ i hi := (hY i).on_exterior hD hi
  separated _ _ _ hne _ _ he i hi := by
    have hsep := fun j hj => GridColor.separated (fun i : ↥D => i.val) (4*s)
      (by omega) hne hi (i := i) (j := j) hj
    exact ⟨(hX i).remote (fun j hj => le_trans (by omega) (hsep j hj)) he,
      (hY i).remote (fun j hj => le_trans (by omega) (hsep j hj)) he⟩
  size c b := by
    apply (Nat.cast_le.mpr (GridColor.card_sites (fun i : ↥D => i.val) (4*s)
      (by omega) Subtype.val_injective c b) : (_ : ℝ) ≤ _).trans
    push_cast
    linarith only [hsize]
  bound_before i ω := hx i _
  bound_after i ω := hy i _

end StressTensor.Affine.Replica
end
