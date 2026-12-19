module

public import StressTensor.IsingIII.RealTime.Chain.Euclidean
public import StressTensor.IsingIII.RealTime.Detection

/-! Detection of a single stress insertion by an arbitrary number of
magnetic letters. Starting at the left cut, reflect the magnetic centers
and reverse the order when taking adjoints. The resulting Euclidean word
has the given stress polarization and the original calibrated kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Detection.Single

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place foot)
open StressTensor.IsingIII.RealTime.Chain

variable {n : ℕ}

/-- Reflection followed by translation to the left stress cut. -/
def centers (d : ℝ) (Y : Config 2 n) : Config 2 n :=
  fun k => Wick.timeMirror.motion (Y k) + d • Radial.axis 0

theorem centers_time (d : ℝ) (Y : Config 2 n) (k : Fin n) :
    centers d Y k 0 = d - Y k 0 := by
  simp [centers, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection,
    Radial.axis, sub_eq_add_neg, add_comm]

theorem centers_foot (d : ℝ) (Y : Config 2 n) (k : Fin n) :
    foot (centers d Y k) = foot (Y k) := by
  ext i
  simp [centers, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection,
    Radial.axis, Diamond.Domain.Magnetic.Plane.foot]

/-- Centers for unit damping of a stress at the origin. -/
def reflected (Y : Config 2 n) : Config 2 n :=
  fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0

theorem centers_unit (Y : Config 2 n) : centers (-1) Y = reflected Y := by
  funext k
  rw [centers, neg_one_smul, reflected, sub_eq_add_neg]

theorem reflected_time (Y : Config 2 n) (k : Fin n) :
    reflected Y k 0 = -(Y k 0) - 1 := by
  rw [← centers_unit, centers_time]
  ring

def slot (n : ℕ) : Fin (n+1) ≃ Fin 1 ⊕ Fin n :=
  (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)).symm.trans
    ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans (Equiv.sumComm _ _))

theorem slot_castSucc (i : Fin n) : slot n i.castSucc = Sum.inr i.rev := by
  simp [slot]

theorem slot_last (n : ℕ) : slot n (Fin.last n) = Sum.inl 0 := by
  simp [slot]

def cuts (d r : ℝ) (b : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  Fin.snoc (fun i : Fin (n+1) => d - b i.rev) r

theorem cuts_left (d r : ℝ) (b : Fin (n+1) → ℝ) (k : Fin n) :
    cuts d r b k.castSucc.castSucc = d - b k.rev.succ := by
  rw [cuts, Fin.snoc_castSucc, Fin.rev_castSucc]

theorem cuts_right (d r : ℝ) (b : Fin (n+1) → ℝ) (k : Fin n) :
    cuts d r b k.castSucc.succ = d - b k.rev.castSucc := by
  rw [cuts, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.rev_succ]

theorem cuts_penultimate (d r : ℝ) {b : Fin (n+1) → ℝ} (hb0 : b 0 = 0) :
    cuts d r b (Fin.last n).castSucc = d := by
  rw [cuts, Fin.snoc_castSucc, Fin.rev_last, hb0, sub_zero]

theorem cuts_last (d r : ℝ) (b : Fin (n+1) → ℝ) :
    cuts d r b (Fin.last n).succ = r := by
  rw [cuts, Fin.succ_last, Fin.snoc_last]

theorem cuts_between (q : Point 2) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Between (centers (q 0 - s) Y) (Equiv.refl _) b) (hb0 : b 0 = 0) :
    Between (Sum.elim (![q] : Config 2 1) Y) (slot n) (cuts (q 0 - s) (q 0 + t) b) := by
  intro k
  cases k using Fin.lastCases with
  | last =>
    rw [slot_last, Sum.elim_inl, cuts_penultimate _ _ hb0, cuts_last]
    change q 0 - s < q 0 ∧ q 0 < q 0 + t
    exact ⟨sub_lt_self _ hs, lt_add_of_pos_right _ ht⟩
  | cast i =>
    rw [slot_castSucc, Sum.elim_inr, cuts_left, cuts_right]
    have hm := hb i.rev
    rw [Equiv.refl_apply, centers_time] at hm
    constructor <;> linarith only [hm.1, hm.2]

theorem exists_zero_cut (X : Config 2 n) (hX : StrictMono fun i => X i 0)
    (hp : ∀ i, 0 < X i 0) :
    ∃ b : Fin (n+1) → ℝ, Between X (Equiv.refl _) b ∧ b 0 = 0 := by
  obtain ⟨b, hb⟩ := exists_cuts (q := X) (e := Equiv.refl _) hX
  refine ⟨Function.update b 0 0, ?_, Function.update_self ..⟩
  intro i
  rw [Equiv.refl_apply, Function.update_of_ne (Fin.succ_ne_zero _)]
  refine ⟨?_, (hb i).2⟩
  by_cases h : i.castSucc = 0
  · rw [h, Function.update_self]
    exact hp i
  rw [Function.update_of_ne h]
  exact (hb i).1

theorem reverse_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F G : Fin n → E →L[ℂ] E)
    (he : ∀ i, G i = (F i.rev).adjoint) (x y : E) :
    ⟪(List.ofFn F).prod x, y⟫_ℂ = ⟪x, (List.ofFn G).prod y⟫_ℂ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ' G, List.concat_eq_append,
      List.prod_append, List.prod_singleton]
    change ⟪F 0 ((List.ofFn fun i : Fin n => F i.succ).prod x), y⟫_ℂ =
      ⟪x, (List.ofFn fun i : Fin n => G i.castSucc).prod (G (Fin.last n) y)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, he, Fin.rev_last]
    exact ih (fun i => F i.succ) (fun i => G i.castSucc)
      (fun i => by rw [he, Fin.rev_castSucc]) _

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

private theorem letter_magnetic (A : Tensor) {u : Fin 1 ⊕ Fin n} {q : Point 2}
    {l r s t : ℝ} {y : Place} (hl : l < q 0) (hr : q 0 < r)
    (hs : 0 < s) (ht : 0 < t) (k : Fin n) (hu : u = Sum.inr k)
    (hy : foot q = y) (he : q 0 - l = s) (he' : r - q 0 = t) :
    letter M D ![A] u q hl hr = magnetic h ha M y hs ht := by
  subst u y s t
  rfl

private theorem letter_stress (A : Tensor) {u : Fin 1 ⊕ Fin n} {q : Point 2}
    {l r s t : ℝ} {y : Place} (hl : l < q 0) (hr : q 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hu : u = Sum.inl 0)
    (hy : foot q = y) (he : q 0 - l = s) (he' : r - q 0 = t) :
    letter M D ![A] u q hl hr = D.bare M y A hs ht := by
  subst u y s t
  rfl

/-- Detection with any stress polarization, arbitrary center and two
independent positive heat times. The same proof covers n = 0. -/
theorem bare_product (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (q : Point 2) (A : Tensor)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Between (centers (q 0 - s) Y) (Equiv.refl _) b) (hb0 : b 0 = 0) :
    ⟪(List.ofFn fun k => magnetic h ha M (foot (centers (q 0 - s) Y k))
      (sub_pos.mpr (hb k).1) (sub_pos.mpr (hb k).2)).prod (GNS.vacuum R),
      D.bare M (foot q) A hs ht (GNS.vacuum R)⟫_ℂ = (T.kernel 1 n ![q] Y ![A] : ℂ) := by
  let Q := Sum.elim (![q] : Config 2 1) Y
  let hc := cuts_between q hs ht Y b hb hb0
  let F := fun k : Fin n => magnetic h ha M (foot (centers (q 0 - s) Y k))
    (sub_pos.mpr (hb k).1) (sub_pos.mpr (hb k).2)
  let G := fun u : Fin (n+1) => letter M D ![A] (slot n u)
    (Q (slot n u)) (hc u).1 (hc u).2
  have hg (k : Fin n) : G k.castSucc = (F k.rev).adjoint := by
    unfold F
    rw [magnetic_adjoint]
    refine letter_magnetic D M A (hc k.castSucc).1 (hc k.castSucc).2
      (sub_pos.mpr (hb k.rev).2) (sub_pos.mpr (hb k.rev).1) k.rev (slot_castSucc k) ?_ ?_ ?_
    · exact (congrArg (fun v => foot (Q v)) (slot_castSucc k)).trans
        (centers_foot (q 0 - s) Y k.rev).symm
    · change Q (slot n k.castSucc) 0 - cuts (q 0 - s) (q 0 + t) b k.castSucc.castSucc =
        b k.rev.succ - centers (q 0 - s) Y k.rev 0
      rw [slot_castSucc, cuts_left, centers_time]
      change Y k.rev 0 - _ = _
      ring
    · change cuts (q 0 - s) (q 0 + t) b k.castSucc.succ - Q (slot n k.castSucc) 0 =
        centers (q 0 - s) Y k.rev 0 - b k.rev.castSucc
      rw [slot_castSucc, cuts_right, centers_time]
      change _ - Y k.rev 0 = _
      ring
  have he : G (Fin.last n) = D.bare M (foot q) A hs ht := by
    refine letter_stress D M A (hc (Fin.last n)).1 (hc (Fin.last n)).2
      hs ht (slot_last n) ?_ ?_ ?_
    · exact congrArg (fun v => foot (Q v)) (slot_last n)
    · rw [slot_last, cuts_penultimate _ _ hb0]
      change q 0 - (q 0 - s) = s
      ring
    · rw [slot_last, cuts_last]
      change q 0 + t - q 0 = t
      ring
  have hw := euclidean_kernel M D hℓ hT (![q] : Config 2 1) Y ![A]
    (slot n) (cuts (q 0 - s) (q 0 + t) b) hc
  change ⟪GNS.vacuum R, (List.ofFn G).prod (GNS.vacuum R)⟫_ℂ = _ at hw
  rw [List.ofFn_succ' G, List.concat_eq_append, List.prod_append, List.prod_singleton, he] at hw
  exact (reverse_inner F (fun k => G k.castSucc) hg (GNS.vacuum R)
    (D.bare M (foot q) A hs ht (GNS.vacuum R))).trans hw

theorem gap_product (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (q : Point 2) (i j : Fin 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Between (centers (q 0 - s) Y) (Equiv.refl _) b) (hb0 : b 0 = 0) :
    ⟪(List.ofFn fun k => magnetic h ha M (foot (centers (q 0 - s) Y k))
      (sub_pos.mpr (hb k).1) (sub_pos.mpr (hb k).2)).prod (GNS.vacuum R),
      D.gap M (foot q) i j hs ht (GNS.vacuum R)⟫_ℂ =
      phase i j * (T.kernel 1 n ![q] Y ![Matrix.single i j 1] : ℂ) := by
  rw [D.gap_inner]
  exact congrArg (phase i j * ·) (bare_product D M hℓ hT q (component i j) hs ht Y b hb hb0)

/-- The left side uses the actual heat-gap magnetic operators for
any valid cuts starting at zero, including the empty magnetic word. -/
theorem bT_product (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (Y : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Between (reflected Y) (Equiv.refl _) b) (hb0 : b 0 = 0) (i j : Fin 3) :
    ⟪(List.ofFn fun k => magnetic h ha M (foot (reflected Y k))
      (sub_pos.mpr (hb k).1) (sub_pos.mpr (hb k).2)).prod (GNS.vacuum R), bT D M i j⟫_ℂ =
      phase i j * (T.kernel 1 n ![0] Y ![Matrix.single i j 1] : ℂ) := by
  have hu := gap_product D M hℓ hT 0 i j one_pos one_pos Y b
  rw [Pi.zero_apply, zero_sub, centers_unit] at hu
  exact hu hb hb0

theorem reflected_cuts (Y : Config 2 n) (hY : StrictMono fun k => -(Y k 0))
    (hp : ∀ k, 1 < -(Y k 0)) :
    ∃ b : Fin (n+1) → ℝ, Between (reflected Y) (Equiv.refl _) b ∧ b 0 = 0 := by
  refine exists_zero_cut _ ?_ ?_
  · intro k l hkl
    simp only [reflected_time]
    exact sub_lt_sub_right (hY hkl) _
  intro k
  rw [reflected_time]
  exact sub_pos.mpr (hp k)

/-- The same cutting planes work for every component and for every
positive calibration of this limit. -/
theorem exists_product (Y : Config 2 n) (hY : StrictMono fun k => -(Y k 0))
    (hp : ∀ k, 1 < -(Y k 0)) :
    ∃ b : Fin (n+1) → ℝ, ∃ hb : Between (reflected Y) (Equiv.refl _) b,
      b 0 = 0 ∧ ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
      IsStressEnergyTensor ν z μ Δ ℓ T C → ∀ i j : Fin 3,
      ⟪(List.ofFn fun k => magnetic h ha M (foot (reflected Y k))
        (sub_pos.mpr (hb k).1) (sub_pos.mpr (hb k).2)).prod (GNS.vacuum R), bT D M i j⟫_ℂ =
        phase i j * (T.kernel 1 n ![0] Y ![Matrix.single i j 1] : ℂ) := by
  obtain ⟨b, hb, h₀⟩ := reflected_cuts Y hY hp
  refine ⟨b, hb, h₀, ?_⟩
  intro ℓ T C hℓ hT
  exact bT_product D M hℓ hT Y b hb h₀

set_option pp.proofs true

#check @centers
#print axioms centers
#check @centers_time
#print axioms centers_time
#check @centers_foot
#print axioms centers_foot
#check @reflected
#print axioms reflected
#check @centers_unit
#print axioms centers_unit
#check @reflected_time
#print axioms reflected_time
#check @slot
#print axioms slot
#check @slot_castSucc
#print axioms slot_castSucc
#check @slot_last
#print axioms slot_last
#check @cuts
#print axioms cuts
#check @cuts_left
#print axioms cuts_left
#check @cuts_right
#print axioms cuts_right
#check @cuts_penultimate
#print axioms cuts_penultimate
#check @cuts_last
#print axioms cuts_last
#check @cuts_between
#print axioms cuts_between
#check @exists_zero_cut
#print axioms exists_zero_cut
#check @reverse_inner
#print axioms reverse_inner
#check @letter_magnetic
#print axioms letter_magnetic
#check @letter_stress
#print axioms letter_stress
#check @bare_product
#print axioms bare_product
#check @gap_product
#print axioms gap_product
#check @bT_product
#print axioms bT_product
#check @reflected_cuts
#print axioms reflected_cuts
#check @exists_product
#print axioms exists_product

end StressTensor.IsingIII.RealTime.Detection.Single
end
