module

public import NonzeroQFT.BalancedLowerSimonCut
public import NonzeroQFT.BalancedLowerSimonToggle
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A weighted injection at a cut proves the unnormalized finite Simon
inequality. The cut chain is recovered from the union modulo two of its
outputs together with the recorded crossing edge. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped symmDiff

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

private theorem vertex_add_self (x : V) : Current.vertex x + Current.vertex x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero _

private theorem binaryBoundary_erase (left right : E → V) {A : Finset E} {e : E} (he : e ∈ A) :
    binaryBoundary left right (A.erase e) =
      binaryBoundary left right A + binaryBoundary left right {e} := by
  have h : A.erase e = A ∆ {e} := by
    ext x
    by_cases hx : x = e
    · subst x
      simp [Finset.mem_symmDiff, he]
    · simp [Finset.mem_symmDiff, hx]
  rw [h, binaryBoundary_symmDiff]

private def simonFiber (left right : E → V) (S : Finset E) (q : V → ZMod 2) : Finset (Finset E) := by
  classical
  exact S.powerset.filter fun A => binaryBoundary left right A = q

private theorem mem_simonFiber {left right : E → V} {S A : Finset E} {q : V → ZMod 2} :
    A ∈ simonFiber left right S q ↔ A ⊆ S ∧ binaryBoundary left right A = q := by
  simp [simonFiber]

private def cutChoice [Fintype V] (left right : E → V) (W : Finset V) (D : Finset E)
    {a z : V} (ha : a ∈ W) (hz : z ∉ W)
    (hD : binaryBoundary left right D = Current.vertex a + Current.vertex z) :
    { c : E × Finset E // c.1 ∈ crossingEdges left right W D ∧
      c.2 ⊆ innerEdges left right W D ∧ binaryBoundary left right c.2 =
        Current.vertex a + Current.vertex (crossingInside left right W c.1) } := by
  classical
  let h := exists_cutChain left right D W ha hz hD
  let e := Classical.choose h
  let hspec := Classical.choose_spec h
  let P := Classical.choose hspec.2
  exact ⟨(e, P), hspec.1, Classical.choose_spec hspec.2⟩

/-- The high-temperature finite Simon inequality before normalization. -/
theorem highTemperatureSum_simon_mul [Fintype V] (left right : E → V) (W : Finset V)
    (T : Finset E) {β : ℝ} (hβ : 0 ≤ β) (a z : V) (ha : a ∈ W) (hz : z ∉ W) :
    highTemperatureSum left right T β (Current.vertex a + Current.vertex z) *
      highTemperatureSum left right (innerEdges left right W T) β 0 ≤
    Real.tanh β * ∑ e ∈ crossingEdges left right W T,
      highTemperatureSum left right (innerEdges left right W T) β
        (Current.vertex a + Current.vertex (crossingInside left right W e)) *
      highTemperatureSum left right T β
        (Current.vertex (crossingOutside left right W e) + Current.vertex z) := by
  classical
  let S := innerEdges left right W T
  let F := simonFiber left right T (Current.vertex a + Current.vertex z) ×ˢ simonFiber left right S 0
  let G (e : E) :=
    simonFiber left right T (Current.vertex (crossingOutside left right W e) + Current.vertex z) ×ˢ
      simonFiber left right S (Current.vertex a + Current.vertex (crossingInside left right W e))
  let q := Real.tanh β
  have hq : 0 ≤ q := by
    dsimp [q]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos _).le
  have hsource (ab : F) := (Finset.mem_product.mp ab.property).imp
    (fun h => mem_simonFiber.mp h) (fun h => mem_simonFiber.mp h)
  let D (ab : F) : {D : Finset E // binaryBoundary left right D = Current.vertex a + Current.vertex z} :=
    ⟨ab.val.1 ∆ ab.val.2, by rw [binaryBoundary_symmDiff, (hsource ab).1.2, (hsource ab).2.2, add_zero]⟩
  let choose (d : {D : Finset E // binaryBoundary left right D = Current.vertex a + Current.vertex z}) :=
    (cutChoice left right W d.val ha hz d.property).val
  let e (ab : F) := (choose (D ab)).1
  let P (ab : F) := (choose (D ab)).2
  have hpick (ab : F) : e ab ∈ crossingEdges left right W (D ab).val ∧
      P ab ⊆ innerEdges left right W (D ab).val ∧ binaryBoundary left right (P ab) =
        Current.vertex a + Current.vertex (crossingInside left right W (e ab)) :=
    (cutChoice left right W (D ab).val ha hz (D ab).property).property
  have hT (ab : F) : (D ab).val ⊆ T := by
    intro c hc
    rcases Finset.mem_symmDiff.mp hc with hc | hc
    · exact (hsource ab).1.1 hc.1
    · exact (Finset.mem_filter.mp ((hsource ab).2.1 hc.1)).1
  have heS (ab : F) : e ab ∉ S := by
    intro h
    have hEnds := (Finset.mem_filter.mp h).2
    exact (Finset.mem_filter.mp (hpick ab).1).2 ⟨fun _ => hEnds.2, fun _ => hEnds.1⟩
  have heB (ab : F) : e ab ∉ ab.val.2 := fun h => heS ab ((hsource ab).2.1 h)
  have heA (ab : F) : e ab ∈ ab.val.1 := by
    rcases Finset.mem_symmDiff.mp (Finset.mem_filter.mp (hpick ab).1).1 with h | h
    · exact h.1
    · exact (heB ab h.1).elim
  have hPS (ab : F) : P ab ⊆ S := by
    intro c hc
    obtain ⟨hD, hends⟩ := Finset.mem_filter.mp ((hpick ab).2.1 hc)
    exact Finset.mem_filter.mpr ⟨hT ab hD, hends⟩
  have heP (ab : F) : e ab ∉ P ab := fun h => heS ab (hPS ab h)
  let f (ab : F) : Σ _ : E, Finset E × Finset E :=
    ⟨e ab, (ab.val.1 ∆ P ab).erase (e ab), ab.val.2 ∆ P ab⟩
  have hf (ab : F) : f ab ∈ (crossingEdges left right W T).sigma G := by
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hT ab (Finset.mem_filter.mp (hpick ab).1).1,
      (Finset.mem_filter.mp (hpick ab).1).2⟩, ?_⟩
    apply Finset.mem_product.mpr
    apply And.intro <;> apply mem_simonFiber.mpr
    · constructor
      · intro c hc
        rcases Finset.mem_symmDiff.mp (Finset.mem_of_mem_erase hc) with hc | hc
        · exact (hsource ab).1.1 hc.1
        · exact (Finset.mem_filter.mp (hPS ab hc.1)).1
      · have hmem : e ab ∈ ab.val.1 ∆ P ab := Finset.mem_symmDiff.mpr (Or.inl ⟨heA ab, heP ab⟩)
        change binaryBoundary left right ((ab.val.1 ∆ P ab).erase (e ab)) = _
        rw [binaryBoundary_erase left right hmem, binaryBoundary_symmDiff, (hsource ab).1.2,
          (hpick ab).2.2, binaryBoundary_singleton, crossing_boundary_singleton left right W]
        let i := crossingInside left right W (e ab)
        let o := crossingOutside left right W (e ab)
        calc
          _ = (Current.vertex a + Current.vertex a) + (Current.vertex i + Current.vertex i) +
              (Current.vertex o + Current.vertex z) := by dsimp [i, o]; abel
          _ = _ := by simp [vertex_add_self, o, f]
    · constructor
      · intro c hc
        rcases Finset.mem_symmDiff.mp hc with hc | hc
        · exact (hsource ab).2.1 hc.1
        · exact hPS ab hc.1
      · change binaryBoundary left right (ab.val.2 ∆ P ab) = _
        rw [binaryBoundary_symmDiff, (hsource ab).2.2, zero_add, (hpick ab).2.2]
  have hrecover (ab : F) : insert (f ab).1 ((f ab).2.1 ∆ (f ab).2.2) = (D ab).val :=
    insert_symmDiff_erase_toggle (heA ab) (heB ab) (heP ab)
  have hinj : Function.Injective f := by
    intro ab cd h
    have hD : D ab = D cd := Subtype.ext ((hrecover ab).symm.trans (h ▸ hrecover cd))
    have hP : P ab = P cd := congrArg (fun d => (choose d).2) hD
    have he : e ab = e cd := congrArg Sigma.fst h
    have hp : (f ab).2 = (f cd).2 := congrArg (fun v : Σ _ : E, Finset E × Finset E => v.2) h
    have ha' : ab.val.1 ∆ P ab = cd.val.1 ∆ P cd := by
      have hab : e ab ∈ ab.val.1 ∆ P ab := Finset.mem_symmDiff.mpr (Or.inl ⟨heA ab, heP ab⟩)
      have hcd : e cd ∈ cd.val.1 ∆ P cd := Finset.mem_symmDiff.mpr (Or.inl ⟨heA cd, heP cd⟩)
      simpa only [f, Finset.insert_erase hab, Finset.insert_erase hcd] using congrArg₂ insert he (congrArg Prod.fst hp)
    have hb' : ab.val.2 ∆ P ab = cd.val.2 ∆ P cd := congrArg Prod.snd hp
    rw [← hP] at ha' hb'
    exact Subtype.ext (Prod.ext
      (by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ P ab) ha')
      (by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ P ab) hb'))
  have hweight (ab : F) : q ^ (ab.val.1.card + ab.val.2.card) =
      q * q ^ ((f ab).2.1.card + (f ab).2.2.card) := by
    have hPD : P ab ⊆ ab.val.1 ∆ ab.val.2 := fun c hc =>
      (Finset.mem_filter.mp ((hpick ab).2.1 hc)).1
    rw [card_erase_toggle_add_card_toggle hPD (heA ab) (heP ab), pow_succ, mul_comm]
  calc
    _ = ∑ ab ∈ F.attach, q ^ (ab.val.1.card + ab.val.2.card) := by
      rw [Finset.sum_attach F (fun ab : Finset E × Finset E => q ^ (ab.1.card + ab.2.card))]
      dsimp only [F]
      rw [Finset.sum_product]
      simp only [highTemperatureSum, simonFiber, S, q, pow_add, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ cd ∈ (crossingEdges left right W T).sigma G, q * q ^ (cd.2.1.card + cd.2.2.card) := by
      apply Finset.sum_le_sum_of_injOn f hinj.injOn
      · intro cd hc
        obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp hc
        exact hf ab
      · exact fun ab _ => (hweight ab).le
      · intro cd _ _
        exact mul_nonneg hq (pow_nonneg hq _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sigma]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_product]
      simp only [pow_add, highTemperatureSum, simonFiber, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      exact Finset.sum_congr rfl fun B _ => mul_comm _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
