module

public import IsingI.Wall.Translate
public import IsingI.Barrier.Tangent

/-! For a slab of k layers, a field supported on its central square has
at least k N² sites. The wall at the origin contains at most 25 N² sites. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter

/-- The central part of the layers n+1 through n+k in the doubled cube. -/
def slab (N n k : ℕ) : Finset ↥(box (2 * N)) :=
  Finset.univ.filter fun y => y.val ∈ box N ∧ (n : ℤ) < y.val 0 ∧ y.val 0 ≤ ↑(n+k)

theorem mem_slab {N n k : ℕ} {y : ↥(box (2 * N))} :
    y ∈ slab N n k ↔ y.val ∈ box N ∧ (n : ℤ) < y.val 0 ∧ y.val 0 ≤ ↑(n+k) := by
  simp [slab]

theorem slab_card {N n k : ℕ} (hN : n + k ≤ N) :
    (k : ℝ) * (N : ℝ)^2 ≤ (slab N n k).card := by
  let row := Fin k × Fin N × Fin N
  let site (t : row) : Site := ![(n : ℤ) + 1 + t.1.val, t.2.1.val, t.2.2.val]
  have hmem (t : row) {M : ℕ} (hM : N ≤ M) : site t ∈ box M := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i <;> simp [site] <;> omega
  let f (t : row) : ↥(box (2 * N)) := ⟨site t, hmem t (by omega)⟩
  have hf (t : row) : f t ∈ slab N n k := by
    rw [mem_slab]
    refine ⟨hmem t le_rfl, ?_⟩
    simp [f, site]
    omega
  have hinj : Function.Injective f := by
    intro t u h
    have he : site t = site u := congrArg Subtype.val h
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    have h₂ := congrFun he 2
    simp [site] at h₀ h₁ h₂
    exact Prod.ext (Fin.ext h₀) (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun t _ => hf t) hinj.injOn
  simp only [row, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hc
  exact_mod_cast hc

/-- Each site on the wall is determined by its two transverse coordinates. -/
theorem wall_dose {N : ℕ} (hN : 0 < N) :
    (∑ x, wall (box (2*N)) x) ≤ 25 * criticalBeta * (N : ℝ)^2 := by
  let W := Finset.univ.filter (fun x : ↥(box (2*N)) => x.val 0 = 0)
  let I := Finset.Icc (-(↑(2*N) : ℤ)) (↑(2*N) : ℤ)
  have hcard : W.card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val 1, x.val 2)) ?_ ?_
    · intro x _
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp x.property 1, Fintype.mem_piFinset.mp x.property 2⟩
    · intro x hx y hy h
      have hx0 := (Finset.mem_filter.mp hx).2
      have hy0 := (Finset.mem_filter.mp hy).2
      apply Subtype.ext
      funext i
      fin_cases i
      · exact hx0.trans hy0.symm
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2
  have hI : I.card ≤ 5 * N := by
    unfold I
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product] at hcard
  have hW : (W.card : ℝ) ≤ (5 * (N : ℝ)) * (5 * (N : ℝ)) := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul hI hI)
  have hsum : (∑ x, wall (box (2*N)) x) = W.card * criticalBeta := by
    simp [wall, ← Finset.sum_filter, W]
  rw [hsum]
  exact (mul_le_mul_of_nonneg_right hW criticalBeta_nonneg).trans_eq (by ring)

/-- One finite box can realize the lower bounds simultaneously on all
layers of a fixed finite interval. -/
theorem eventually_slab {n k : ℕ} {A : ℝ}
    (h : ∀ i ∈ Finset.Ioc n (n+k), ¬AtLevel i A) :
    ∀ᶠ N : ℕ in atTop, ∀ y ∈ slab N n k,
      A ≤ mean (J (box (2*N))) (wall (box (2*N))) y := by
  have h' : ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.Ioc n (n+k), ∀ y : ↥(box (2*N)),
      y.val ∈ box N → y.val 0 = (i : ℤ) →
      A < mean (J (box (2*N))) (wall (box (2*N))) y :=
    (eventually_all_finset _).2 fun i hi => eventually_above (h i hi)
  filter_upwards [h'] with N hN y hy
  obtain ⟨hm, hl, hu⟩ := mem_slab.mp hy
  exact (hN (y.val 0).toNat (Finset.mem_Ioc.mpr (by omega)) y hm (by omega)).le

/-- Uniform positive field of strength h on the central slab. -/
def body (N n k : ℕ) (h : ℝ) (y : ↥(box (2*N))) : ℝ :=
  if y ∈ slab N n k then h else 0

theorem body_nonneg (N n k : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ body N n k h :=
  fun _ => ite_nonneg hh le_rfl

/-- The plane at depth n cuts all nearest-neighbor paths from the wall
to the interior body source. -/
theorem separates (N n k : ℕ) (h : ℝ) :
    Barrier.Separates (J (box (2*N))) {x | x.val 0 = (n : ℤ)}
      (wall (box (2*N))) (body N n k h) := by
  refine ⟨{x | x.val 0 ≤ (n : ℤ)}, ?_, ?_, ?_⟩
  · intro x hx
    change ¬x.val 0 ≤ (n : ℤ) at hx
    exact ite_eq_right (by omega : x.val 0 ≠ 0)
  · intro y hy
    change y.val 0 ≤ (n : ℤ) at hy
    exact ite_eq_right fun hm => (mem_slab.mp hm).2.1.not_ge hy
  · intro x y hx hy hx' _
    change x.val 0 ≤ (n : ℤ) at hx
    change ¬y.val 0 ≤ (n : ℤ) at hy
    change x.val 0 ≠ (n : ℤ) at hx'
    constructor <;> apply Finset.sum_eq_zero <;> intro i _ <;> apply ite_eq_right <;>
      intro he <;> have h0 := congrFun he 0 <;>
      by_cases hi : i = (0 : Fin 3) <;> simp [hi, eq_comm (a := (0 : Fin 3)) (b := i)] at h0 <;> omega

/-- A homogeneous-field cap controls every body-only response. -/
theorem mean_body_le (N n k : ℕ) {h A : ℝ} (hh : 0 ≤ h)
    (hb : ∀ (D : Finset Site) (x : ↥D), mean (J D) (fun _ => h) x ≤ A)
    (x : ↥(box (2*N))) : mean (J (box (2*N))) (body N n k h) x ≤ A := by
  refine (mean_mono _ (J_nonneg _) _ _ ?_ x).trans (hb _ x)
  intro y
  unfold body
  split <;> first | exact hh | exact le_rfl

/-- Two sources on opposite sides have small combined response on the
separator if the wall alone and the homogeneous field obey their caps. -/
theorem mean_separator_le (N k : ℕ) {n : ℕ} {h A A' : ℝ} (hh : 0 ≤ h)
    (hw : AtLevel n A')
    (hb : ∀ (D : Finset Site) (x : ↥D), mean (J D) (fun _ => h) x ≤ A / 4)
    (x : ↥(box (2*N))) (hx : x.val 0 = (n : ℤ)) :
    mean (J (box (2*N))) (wall (box (2*N)) + body N n k h) x ≤ A' + A / 2 := by
  refine (mean_add_le (J_nonneg _) _ (body_nonneg _ _ _ hh) x).trans ?_
  exact add_le_add (hw _ x hx) (by linarith only [mean_body_le N n k hh hb x])

end IsingI.Wall
end
