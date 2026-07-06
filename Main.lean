import Mathlib

open scoped BigOperators
open scoped Topology

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Derivations on `Cᵏ(ℝ)` are trivial (for finite `k ≥ 1`)

We model a derivation on `Cᵏ(ℝ, ℝ)` as a map `D : (ℝ → ℝ) → (ℝ → ℝ)` which
* sends `Cᵏ` functions to `Cᵏ` functions (`maps`),
* is `ℝ`-linear on `Cᵏ` inputs (`map_add`, `map_smul`),
* satisfies the Leibniz rule on `Cᵏ` inputs (`leibniz`).

The main theorem `IsDerivation.eq_zero` shows that for finite `k ≥ 1` every such
derivation vanishes on every `Cᵏ` function.

This follows König–Milman's argument:
* `locality`: `D` is a local operator.
* Taylor reduction: `D f p` depends only on the `k`-jet of `f` at `p`.
* Hence `D f = d · f'` with `d = D id ∈ Cᵏ`.
* Finally the requirement that `D` land in `Cᵏ` forces `d = 0`.
-/

namespace DerivationCk

/-- A derivation on `Cᵏ(ℝ, ℝ)`, presented as a map on all of `ℝ → ℝ` whose
defining properties are only required on `Cᵏ` inputs. -/
structure IsDerivation (k : ℕ) (D : (ℝ → ℝ) → (ℝ → ℝ)) : Prop where
  maps : ∀ f, ContDiff ℝ k f → ContDiff ℝ k (D f)
  map_add : ∀ f g, ContDiff ℝ k f → ContDiff ℝ k g → D (f + g) = D f + D g
  map_smul : ∀ (c : ℝ) f, ContDiff ℝ k f → D (c • f) = c • D f
  leibniz : ∀ f g, ContDiff ℝ k f → ContDiff ℝ k g →
    D (f * g) = D f * g + f * D g

variable {k : ℕ} {D : (ℝ → ℝ) → (ℝ → ℝ)}

/-- The monomial `x ↦ (x - p)^n`. -/
def mono (p : ℝ) (n : ℕ) : ℝ → ℝ := fun x => (x - p) ^ n

lemma contDiff_mono (p : ℝ) (n : ℕ) : ContDiff ℝ k (mono p n) := by
  unfold mono; fun_prop

/-- `D 0 = 0`. -/
lemma IsDerivation.map_zero (hD : IsDerivation k D) : D 0 = 0 := by
  have h : ContDiff ℝ (k : ℕ) (0 : ℝ → ℝ) := contDiff_const
  have := hD.map_smul 0 0 h
  simpa using this

/-
`D` applied to the constant function `1` is `0`.
-/
lemma IsDerivation.map_one (hD : IsDerivation k D) : D 1 = 0 := by
  obtain ⟨ _, _, _, _ ⟩ := hD;
  rename_i h1 h2 h3 h4;
  have := h4 1 1 ( contDiff_const ) ( contDiff_const );
  simp_all +decide [ funext_iff ]

/-
`D` annihilates constants.
-/
lemma IsDerivation.map_const (hD : IsDerivation k D) (c : ℝ) :
    D (fun _ => c) = 0 := by
  convert hD.map_smul c 1 _ using 2;
  · aesop;
  · rw [ hD.map_one, smul_zero ];
  · exact contDiff_const

/-
Sum rule: `D` commutes with finite sums of `Cᵏ` functions.
-/
lemma IsDerivation.map_sum (hD : IsDerivation k D) {ι : Type*} (s : Finset ι)
    (g : ι → (ℝ → ℝ)) (hg : ∀ i ∈ s, ContDiff ℝ k (g i)) :
    D (∑ i ∈ s, g i) = ∑ i ∈ s, D (g i) := by
  induction' s using Finset.induction with i s hi ih;
  convert hD.map_zero;
  simp +decide [*];
  convert hD.map_add _ _ ( hg i ( Finset.mem_insert_self i s ) ) ( ContDiff.sum fun j hj => hg j ( Finset.mem_insert_of_mem hj ) ) using 1;
  exact congr_arg _ ( funext fun x => by simp +decide [ Finset.sum_apply ] );
  convert rfl;
  convert ih fun j hj => hg j ( Finset.mem_insert_of_mem hj ) using 1;
  congr! 1;
  exact funext fun x => by simp +decide [ Finset.sum_apply ];
  exact Classical.decEq ι

/-
**Locality (Lemma 1).** If two `Cᵏ` functions agree on an open set `I`,
then their images under `D` agree on `I`.
-/
lemma IsDerivation.locality (hD : IsDerivation k D) {f₁ f₂ : ℝ → ℝ}
    (h1 : ContDiff ℝ k f₁) (h2 : ContDiff ℝ k f₂) {I : Set ℝ} (hI : IsOpen I)
    (hagree : ∀ x ∈ I, f₁ x = f₂ x) : ∀ p ∈ I, D f₁ p = D f₂ p := by
  intro p hp
  have h_diff : D (f₁ - f₂) p = 0 := by
    obtain ⟨r, hr⟩ : ∃ r > 0, Metric.closedBall p r ⊆ I := by
      exact Metric.nhds_basis_closedBall.mem_iff.mp ( hI.mem_nhds hp );
    -- Build a smooth bump `g : ℝ → ℝ` centered at p with `g p = 1`, `g` smooth (ContDiff ℝ k after coercion), and `g x = 0` for `x ∉ closedBall p r` (so `g x = 0` whenever `x ∉ I`).
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ k g ∧ g p = 1 ∧ ∀ x, x ∉ Metric.closedBall p r → g x = 0 := by
      obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ k g ∧ g p = 1 ∧ ∀ x, x ∉ Metric.ball p r → g x = 0 := by
        have := @exists_contDiff_tsupport_subset;
        specialize this ( Metric.ball_mem_nhds p hr.1 );
        exact ↑k;
        obtain ⟨ g, hg₁, hg₂, hg₃, hg₄, hg₅ ⟩ := this; exact ⟨ g, hg₃, hg₅, fun x hx => by_contra fun hx' => hx <| by simpa [ hx' ] using hg₁ <| subset_closure <| by aesop ⟩ ;
      exact ⟨ g, hg.1, hg.2.1, fun x hx => hg.2.2 x <| fun hx' => hx <| Metric.ball_subset_closedBall hx' ⟩;
    -- Since $w * g = 0$, we have $D(w * g) = D(0) = 0$.
    have h_zero : D ((f₁ - f₂) * g) = 0 := by
      convert hD.map_zero using 2 ; ext x ; by_cases hx : x ∈ Metric.closedBall p r <;> simp_all +decide [ sub_eq_iff_eq_add ];
      exact Or.inl <| hagree x <| hr.2 hx;
    have := hD.leibniz ( f₁ - f₂ ) g ( h1.sub h2 ) hg.1; simp_all +decide [ funext_iff ] ;
    simpa [ hg.2.1, hagree p hp ] using h_zero p;
  have := hD.map_add ( f₁ - f₂ ) f₂; simp_all +decide [ sub_eq_add_neg ] ;
  exact congr_fun ( this ( h1.add ( h2.neg ) ) ) p ▸ by aesop;

/-- The degree-`k` Taylor polynomial of `f` at `p`, as a function. -/
noncomputable def taylor (f : ℝ → ℝ) (p : ℝ) : ℝ → ℝ :=
  fun x => ∑ n ∈ Finset.range (k + 1),
    iteratedDeriv n f p / (Nat.factorial n) * (x - p) ^ n

lemma contDiff_taylor (f : ℝ → ℝ) (p : ℝ) : ContDiff ℝ k (taylor (k := k) f p) := by
  unfold taylor
  apply ContDiff.sum
  intro i _
  fun_prop

/-
The Taylor polynomial matches the `k`-jet of `f` at `p`.
-/
lemma iteratedDeriv_taylor (f : ℝ → ℝ) (p : ℝ)
    {m : ℕ} (hm : m ≤ k) :
    iteratedDeriv m (taylor (k := k) f p) p = iteratedDeriv m f p := by
  unfold taylor; simp +decide [ iteratedDeriv_eq_iterate ] ;
  -- By definition of iterated derivative, we can write
  have h_iter_deriv : deriv^[m] (fun x => ∑ n ∈ Finset.range (k + 1), (deriv^[n] f p / (Nat.factorial n)) * (x - p) ^ n) = fun x => ∑ n ∈ Finset.range (k + 1), (deriv^[n] f p / (Nat.factorial n)) * deriv^[m] (fun x => (x - p) ^ n) x := by
    refine' Nat.recOn m _ _ <;> simp_all +decide [ Function.iterate_succ_apply' ];
    intro n hn; ext x; norm_num [ hn, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _ ] ;
    -- By definition of iterated derivative, we can write the nth derivative of $(x - p)^n$ as $n!$.
    have h_iter_deriv_mono : ∀ n m : ℕ, deriv^[m] (fun x => (x - p) ^ n) = fun x => (Nat.descFactorial n m : ℝ) * (x - p) ^ (n - m) := by
      intro n m; induction' m with m ih generalizing n <;> simp_all +decide [ Function.iterate_succ_apply' ] ;
      exact funext fun x => by rw [ Nat.sub_sub ] ; ring;
    norm_num [ h_iter_deriv_mono ];
  -- By definition of iterated derivative, we can write the m-th derivative of $(x - p)^n$ as:
  have h_iter_deriv_mono : ∀ m n : ℕ, deriv^[m] (fun x => (x - p) ^ n) = fun x => Nat.descFactorial n m * (x - p) ^ (n - m) := by
    intro m n; induction' m with m ih generalizing n <;> simp_all +decide [ Function.iterate_succ_apply' ] ; ring;
    exact funext fun x => by rw [ Nat.sub_sub, add_comm ] ; ring;
  simp_all +decide;
  rw [ Finset.sum_eq_single m ] <;> simp_all +decide [ Nat.descFactorial_self, Nat.factorial_ne_zero ];
  exact fun n hn hnm => Or.inr <| Classical.or_iff_not_imp_left.2 fun hnm' => Nat.sub_ne_zero_of_lt <| lt_of_le_of_ne ( le_of_not_gt hnm' ) ( Ne.symm hnm )

/-
The glued function has the glued derivative, given order-0 and order-1 matching.
-/
lemma glue_hasDerivAt {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ) (h0 : f p = g p) (h1 : deriv f p = deriv g p) (x : ℝ) :
    HasDerivAt (fun x => if x ≤ p then f x else g x)
      (if x ≤ p then deriv f x else deriv g x) x := by
  by_cases hx : x = p;
  · have h_lhs : HasDerivWithinAt (fun x => if x ≤ p then f x else g x) (deriv f p) (Set.Iic p) p := by
      convert hf.differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ _ using 1;
      · filter_upwards [ self_mem_nhdsWithin ] with x hx using if_pos hx;
      · norm_num;
    have h_rhs : HasDerivWithinAt (fun x => if x ≤ p then f x else g x) (deriv g p) (Set.Ici p) p := by
      have h_rhs : HasDerivWithinAt g (deriv g p) (Set.Ici p) p := by
        exact hg.differentiableAt.hasDerivAt.hasDerivWithinAt;
      convert h_rhs.congr_of_eventuallyEq _ _ using 1;
      · filter_upwards [ self_mem_nhdsWithin ] with x hx using by cases eq_or_lt_of_le hx.out <;> aesop;
      · aesop;
    simp_all +decide;
    simpa using h_lhs.union h_rhs;
  · by_cases hx' : x ≤ p;
    · simpa [ hx', hx ] using HasDerivAt.congr_of_eventuallyEq ( hf.differentiableAt.hasDerivAt ) ( Filter.eventuallyEq_of_mem ( Iio_mem_nhds ( lt_of_le_of_ne hx' hx ) ) fun y hy => if_pos hy.out.le );
    · simpa [ hx' ] using HasDerivAt.congr_of_eventuallyEq ( hg.differentiableAt.hasDerivAt ) ( Filter.eventuallyEq_of_mem ( Ioi_mem_nhds ( lt_of_not_ge hx' ) ) fun y hy => if_neg hy.out.not_ge )

/-
**Gluing lemma.** If `f` and `g` are `Cᵏ` and share the same `k`-jet at `p`,
the function that equals `f` for `x ≤ p` and `g` for `x > p` is `Cᵏ`.
-/
lemma contDiff_glue {f g : ℝ → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (p : ℝ) (hmatch : ∀ m ≤ k, iteratedDeriv m f p = iteratedDeriv m g p) :
    ContDiff ℝ k (fun x => if x ≤ p then f x else g x) := by
  induction' k with k ih generalizing f g;
  · simp_all +decide;
    apply_rules [ Continuous.if_le, continuous_const ];
    · exact continuous_id;
    · aesop;
  · have h_diff : Differentiable ℝ (fun x => if x ≤ p then f x else g x) := by
      intro x;
      have := glue_hasDerivAt ( show Differentiable ℝ f from hf.differentiable ( by norm_num ) ) ( show Differentiable ℝ g from hg.differentiable ( by norm_num ) ) p ( by simpa using hmatch 0 bot_le ) ( by simpa [ iteratedDeriv_succ ] using hmatch 1 ( by norm_num ) ) x; exact this.differentiableAt;
    have h_deriv : ∀ x, deriv (fun x => if x ≤ p then f x else g x) x = if x ≤ p then deriv f x else deriv g x := by
      intro x;
      convert HasDerivAt.deriv ( glue_hasDerivAt ( hf.differentiable ( by norm_num ) ) ( hg.differentiable ( by norm_num ) ) p _ _ x ) using 1;
      · simpa using hmatch 0 bot_le;
      · simpa [ iteratedDeriv_succ ] using hmatch 1 ( by norm_num );
    have h_cont_diff : ContDiff ℝ k (deriv (fun x => if x ≤ p then f x else g x)) := by
      rw [ show deriv _ = _ from funext h_deriv ];
      apply ih;
      · fun_prop;
      · fun_prop;
      · intro m hm; specialize hmatch ( m + 1 ) ( by linarith ) ; simp_all +decide [ iteratedDeriv_succ' ] ;
    simp +zetaDelta at *;
    rw [ contDiff_succ_iff_deriv ] ; aesop

/-
**Taylor reduction (Lemma 2).** `D f p` depends only on the `k`-jet of `f`
at `p`; concretely it equals `D` applied to the Taylor polynomial.
-/
lemma IsDerivation.taylor_reduction (hD : IsDerivation k D) {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (p : ℝ) :
    D f p = D (taylor (k := k) f p) p := by
  -- Let `T := taylor f p` (which is `ContDiff ℝ k` by `contDiff_taylor`).
  set T := taylor (k := k) f p with hT;
  -- By `iteratedDeriv_taylor`, for all `m ≤ k`, `iteratedDeriv m f p = iteratedDeriv m T p`; hence `contDiff_glue hf (contDiff_taylor f p) p (…)` gives `ContDiff ℝ k G`.
  have h_cont_diff_G : ContDiff ℝ k (fun x => if x ≤ p then f x else T x) := by
    apply contDiff_glue hf (contDiff_taylor f p) p;
    exact fun m hm => Eq.symm ( iteratedDeriv_taylor f p hm );
  -- By locality, $D G = D f$ on $(-\infty, p)$ and $D G = D T$ on $(p, \infty)$.
  have h_left : ∀ x ∈ Set.Iio p, D (fun x => if x ≤ p then f x else T x) x = D f x := by
    intros x hx;
    apply hD.locality h_cont_diff_G hf (isOpen_Iio);
    exacts [ fun x hx => if_pos hx.out.le, hx ]
  have h_right : ∀ x ∈ Set.Ioi p, D (fun x => if x ≤ p then f x else T x) x = D T x := by
    intro x hx;
    apply hD.locality;
    any_goals exact Set.Ioi p;
    · exact h_cont_diff_G;
    · exact contDiff_taylor f p;
    · exact isOpen_Ioi;
    · exact fun x hx => if_neg hx.out.not_ge;
    · exact hx;
  -- By continuity, $D G p = D f p$ and $D G p = D T p$.
  have h_cont_left : Filter.Tendsto (fun x => D (fun x => if x ≤ p then f x else T x) x) (nhdsWithin p (Set.Iio p)) (nhds (D f p)) := by
    have h_cont_left : ContinuousAt (fun x => D f x) p := by
      exact hD.maps f hf |> ContDiff.continuous |> Continuous.continuousAt;
    exact Filter.Tendsto.congr' ( Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => by rw [ h_left x hx ] ) ( h_cont_left.mono_left inf_le_left )
  have h_cont_right : Filter.Tendsto (fun x => D (fun x => if x ≤ p then f x else T x) x) (nhdsWithin p (Set.Ioi p)) (nhds (D T p)) := by
    have h_cont_right : Filter.Tendsto (fun x => D T x) (nhdsWithin p (Set.Ioi p)) (nhds (D T p)) := by
      exact hD.maps T ( contDiff_taylor f p ) |> fun h => h.continuous.continuousWithinAt;
    exact Filter.Tendsto.congr' ( Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => by rw [ h_right x hx ] ) h_cont_right;
  have h_cont_eq : ContinuousAt (fun x => D (fun x => if x ≤ p then f x else T x) x) p := by
    have := hD.maps ( fun x => if x ≤ p then f x else T x ) h_cont_diff_G;
    exact this.continuous.continuousAt;
  linarith [ tendsto_nhds_unique h_cont_left ( h_cont_eq.mono_left inf_le_left ), tendsto_nhds_unique h_cont_right ( h_cont_eq.mono_left inf_le_left ) ]

/-
Power rule consequence: for `n ≥ 2`, `D (mono p n) p = 0`.
-/
lemma IsDerivation.mono_high (hD : IsDerivation k D) (p : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    D (mono p n) p = 0 := by
  rcases n with ( _ | _ | n ) <;> simp_all +arith +decide;
  convert hD.leibniz ( mono p 1 ) ( mono p ( n + 1 ) ) ( by exact contDiff_mono _ _ ) ( by exact contDiff_mono _ _ ) |> congrFun <| p using 1;
  · congr ; ext ; simp +decide [ mono ] ; ring;
  · unfold mono; norm_num;

/-
`D (mono p 1) p = D id p`.
-/
lemma IsDerivation.mono_one (hD : IsDerivation k D) (p : ℝ) :
    D (mono p 1) p = D (fun x => x) p := by
  -- By the sum rule, we can split $D (mono p 1)$ into $D (fun x => x)$ and $D (fun _ => -p)$.
  have h_split : D (mono p 1) = D (fun x => x) + D (fun _ => -p) := by
    convert hD.map_add ( fun x => x ) ( fun _ => -p ) ( contDiff_id ) ( contDiff_const ) using 1;
    congr ; ext ; norm_num [ mono ] ; ring;
  have := hD.map_const ( -p ) ; aesop;

/-- The coefficient function `d = D id`. -/
noncomputable def dfun (D : (ℝ → ℝ) → (ℝ → ℝ)) : ℝ → ℝ := D (fun x => x)

lemma contDiff_dfun (hD : IsDerivation k D) : ContDiff ℝ k (dfun D) := by
  apply hD.maps
  fun_prop

/-- `taylor f p` written as a `Finset` sum of scaled monomials. -/
lemma taylor_eq_sum (f : ℝ → ℝ) (p : ℝ) :
    taylor (k := k) f p =
      ∑ n ∈ Finset.range (k + 1),
        (iteratedDeriv n f p / (Nat.factorial n)) • mono p n := by
  funext x
  simp only [taylor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono]

/-- **Representation (Lemma 3).** For every `Cᵏ` function `f`,
`D f = d · f'` where `d = D id`. -/
lemma IsDerivation.repr (hD : IsDerivation k D) (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) :
    D f = fun x => dfun D x * deriv f x := by
  have h_sum : ∀ p, D (taylor (k := k) f p) p =
      ∑ n ∈ Finset.range (k + 1),
        (iteratedDeriv n f p / (Nat.factorial n)) * D (mono p n) p := by
    intro p
    rw [taylor_eq_sum, hD.map_sum, Finset.sum_apply]
    · exact Finset.sum_congr rfl fun _ _ =>
        congr_fun (hD.map_smul _ _ (contDiff_mono _ _)) _
    · exact fun i _ => ContDiff.smul contDiff_const (contDiff_mono p i)
  ext p
  rw [hD.taylor_reduction hf p, h_sum p, Finset.sum_eq_single 1]
  · rw [hD.mono_one, iteratedDeriv_one]
    simp only [dfun, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  · intro b _ hb1
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · have h0 : D (mono p 0) p = 0 := by
          have hc : mono p 0 = (fun _ => (1:ℝ)) := by funext x; simp [mono]
          rw [hc]; exact congr_fun (hD.map_const 1) p
        rw [h0]; ring
      · exact absurd rfl hb1
    · rw [hD.mono_high p hb]; ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A `Cᵏ` function whose derivative is the (only `Cᵏ⁻¹`) function
`x ↦ (max (x - p) 0)^k`. -/
noncomputable def posAnti (p : ℝ) : ℝ → ℝ :=
  fun x => (max (x - p) 0) ^ (k + 1) / (k + 1)

/-
The positive-part power `x ↦ (max x 0)^m` has derivative `m·(max x 0)^(m-1)`
(for exponent `m ≥ 2`, this holds even at `0`).
-/
lemma hasDerivAt_posPow {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0) ^ m) ((m : ℝ) * (max y 0) ^ (m - 1)) y := by
  by_cases hy' : y = 0;
  · rw [ hasDerivAt_iff_tendsto_slope_zero ] ; rcases m with ( _ | _ | m ) <;> simp_all +decide [ pow_succ' ];
    -- We'll use the fact that |t⁻¹ * (max t 0 * (max t 0 * max t 0 ^ m))| ≤ |t|^(m+1).
    have h_bound : ∀ t : ℝ, |t⁻¹ * (max t 0 * (max t 0 * max t 0 ^ m))| ≤ |t|^(m+1) := by
      intro t; by_cases ht : t = 0 <;> simp +decide [ ht, abs_mul, abs_inv, pow_succ' ] ; ring_nf ;
      cases max_cases t 0 <;> simp +decide [ * ];
      rw [ inv_mul_eq_div, div_le_iff₀ ] <;> nlinarith [ abs_pos.mpr ht, abs_mul_abs_self t ];
    exact squeeze_zero_norm ( fun t => h_bound t ) ( tendsto_nhdsWithin_of_tendsto_nhds ( Continuous.tendsto' ( by continuity ) _ _ ( by norm_num ) ) );
  · cases max_cases y 0 <;> simp_all +decide;
    · exact HasDerivAt.congr_of_eventuallyEq ( by simpa using hasDerivAt_pow m y ) ( Filter.eventuallyEq_of_mem ( Ioi_mem_nhds <| lt_of_le_of_ne ‹_› <| Ne.symm hy' ) fun x hx => by rw [ max_eq_left hx.out.le ] );
    · convert HasDerivAt.congr_of_eventuallyEq ( hasDerivAt_const _ _ ) ?_ using 1;
      exacts [ by rw [ zero_pow ( Nat.sub_ne_zero_of_lt hm ) ] ; ring, 0, Filter.eventuallyEq_of_mem ( Iio_mem_nhds ( show y < 0 by linarith ) ) fun x hx => by simp +decide [ max_eq_right hx.out.le, show m ≠ 0 by linarith ] ]

/-
`x ↦ (max x 0)^(n+1)` is `Cⁿ`.
-/
lemma contDiff_posPow (n : ℕ) :
    ContDiff ℝ n (fun y : ℝ => (max y 0) ^ (n + 1)) := by
  induction' n with n ih;
  · simp +zetaDelta at *;
    fun_prop;
  · have h_deriv : ∀ y : ℝ, HasDerivAt (fun y => (max y 0)^(n + 2)) ((n + 2 : ℝ) * (max y 0)^(n + 1)) y := by
      exact fun y => mod_cast hasDerivAt_posPow ( by linarith ) y;
    norm_num [ contDiff_succ_iff_deriv ];
    exact ⟨ fun y => ( h_deriv y |> HasDerivAt.differentiableAt ), by rw [ show deriv _ = _ from funext fun y => HasDerivAt.deriv ( h_deriv y ) ] ; exact ContDiff.mul ( contDiff_const ) ih ⟩

lemma contDiff_posAnti (p : ℝ) : ContDiff ℝ k (posAnti (k := k) p) := by
  exact ContDiff.div_const
    ((contDiff_posPow k).comp (contDiff_id.sub contDiff_const)) _

lemma deriv_posAnti (hk : 1 ≤ k) (p : ℝ) :
    deriv (posAnti (k := k) p) = fun x => (max (x - p) 0) ^ k := by
  funext x;
  convert HasDerivAt.deriv ( HasDerivAt.div_const ( hasDerivAt_posPow ( by linarith : 2 ≤ k + 1 ) ( x - p ) |> HasDerivAt.comp x <| hasDerivAt_id' x |> HasDerivAt.sub <| hasDerivAt_const _ _ ) ( k + 1 : ℝ ) ) using 1 ; norm_num [ Nat.cast_add_one_ne_zero ]

/-- Derivative of the positive-part power as a function (exponent `≥ 2`). -/
lemma deriv_posPow {m : ℕ} (hm : 2 ≤ m) :
    deriv (fun x : ℝ => (max x 0) ^ m) = fun x => (m : ℝ) * (max x 0) ^ (m - 1) := by
  funext x; exact (hasDerivAt_posPow hm x).deriv

/-
The positive part `x ↦ max x 0` is not differentiable at `0`.
-/
lemma not_differentiableAt_posPart :
    ¬ DifferentiableAt ℝ (fun x : ℝ => max x 0) 0 := by
  exact fun h => not_differentiableAt_abs_zero <| by convert h.const_mul 2 |> DifferentiableAt.sub <| differentiableAt_id using 1; ext x; cases max_cases x 0 <;> cases abs_cases x <;> simp +decide [ * ] <;> linarith;

/-
Local consequence of `ContDiffAt`: lower iterated derivatives are differentiable.
-/
lemma contDiffAt_differentiableAt_iteratedDeriv
    {f : ℝ → ℝ} {n m : ℕ} (x : ℝ) (h : ContDiffAt ℝ n f x) (hm : m < n) :
    DifferentiableAt ℝ (iteratedDeriv m f) x := by
  by_contra h_not_diff;
  obtain ⟨u, hu⟩ : ∃ u : Set ℝ, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ (m + 1) f u := by
    have := h.eventually ( by aesop );
    rw [ eventually_nhds_iff ] at this;
    obtain ⟨ u, hu₁, hu₂, hu₃ ⟩ := this; exact ⟨ u, hu₂, hu₃, fun y hy => hu₁ y hy |> ContDiffAt.contDiffWithinAt |> ContDiffWithinAt.of_le <| mod_cast by linarith ⟩ ;
  have h_diff : DifferentiableOn ℝ (iteratedDeriv m f) u := by
    have h_diff : ∀ k ≤ m, ContDiffOn ℝ (↑(m + 1 - k)) (iteratedDeriv k f) u := by
      intro k hk; induction' k with k ih <;> simp_all +decide [ iteratedDeriv_succ ] ;
      convert ih ( Nat.le_of_lt hk ) |> fun h => h.deriv_of_isOpen hu.1 _ using 1;
      norm_cast ; omega;
    exact h_diff m le_rfl |> ContDiffOn.differentiableOn <| by norm_num;
  exact h_not_diff <| h_diff.differentiableAt <| hu.1.mem_nhds hu.2.1

/-
The `j`-th derivative of `x ↦ (max x 0)^k` (for `j < k`).
-/
lemma iteratedDeriv_posPow_eq (j : ℕ) (hj : j < k) :
    iteratedDeriv j (fun x : ℝ => (max x 0) ^ k)
      = fun x => (↑(k.descFactorial j) : ℝ) * (max x 0) ^ (k - j) := by
  induction' j with j ih <;> simp_all +decide [ iteratedDeriv_succ ];
  rw [ ih ( Nat.lt_of_succ_lt hj ) ];
  ext x; norm_num [ mul_assoc, mul_comm, mul_left_comm, Nat.sub_sub ];
  convert congr_arg ( fun f => ( k.descFactorial j : ℝ ) * f ) ( deriv_posPow ( show 2 ≤ k - j from Nat.le_sub_of_add_le ( by linarith ) ) |> congr_fun <| x ) using 1 ; ring;
  rw [ Nat.sub_sub, add_comm ]

/-- The base case `p = 0` of the non-smoothness lemma. -/
lemma not_contDiffAt_posPow_zero (hk : 1 ≤ k) :
    ¬ ContDiffAt ℝ k (fun x : ℝ => (max x 0) ^ k) 0 := by
  intro h
  -- the `(k-1)`-th iterated derivative would be differentiable at `0`
  have hdiff : DifferentiableAt ℝ
      (iteratedDeriv (k - 1) (fun x : ℝ => (max x 0) ^ k)) 0 :=
    contDiffAt_differentiableAt_iteratedDeriv 0 h (by omega)
  -- but it equals `c · (max · 0)` with `c ≠ 0`, which is not differentiable at `0`
  have hval : iteratedDeriv (k - 1) (fun x : ℝ => (max x 0) ^ k)
      = fun x => (↑(k.descFactorial (k - 1)) : ℝ) * max x 0 := by
    rw [iteratedDeriv_posPow_eq (k - 1) (by omega)]
    funext x; rw [show k - (k - 1) = 1 from by omega, pow_one]
  rw [hval] at hdiff
  have hcne : (↑(k.descFactorial (k - 1)) : ℝ) ≠ 0 := by
    have : k.descFactorial (k - 1) ≠ 0 := by
      simp only [ne_eq, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have hd : DifferentiableAt ℝ (fun x : ℝ => max x 0) 0 := by
    have h2 := hdiff.const_mul (↑(k.descFactorial (k - 1)) : ℝ)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hcne, one_mul] using h2
  exact not_differentiableAt_posPart hd

/-- The function `x ↦ (max (x - p) 0)^k` is *not* `Cᵏ` at `p` (for `k ≥ 1`). -/
lemma not_contDiffAt_posPow (hk : 1 ≤ k) (p : ℝ) :
    ¬ ContDiffAt ℝ k (fun x => (max (x - p) 0) ^ k) p := by
  intro h
  apply not_contDiffAt_posPow_zero hk (k := k)
  have hcomp : ContDiffAt ℝ k
      ((fun y => (max (y - p) 0) ^ k) ∘ (fun x => x + p)) 0 :=
    ContDiffAt.comp 0 (by simpa using h) (by fun_prop)
  have heq : ((fun y => (max (y - p) 0) ^ k) ∘ (fun x => x + p))
      = fun x : ℝ => (max x 0) ^ k := by
    funext x; simp
  rwa [heq] at hcomp

/-
The coefficient `d = D id` is identically zero.
-/
lemma IsDerivation.dfun_eq_zero (hD : IsDerivation k D) (hk : 1 ≤ k) :
    dfun D = 0 := by
  apply funext;
  intro p₀
  by_contra h_nonzero
  have h_cont_diff : ContDiff ℝ k (D (posAnti (k := k) p₀)) := by
    exact hD.maps _ ( contDiff_posAnti _ );
  have h_eq : ∀ᶠ x in nhds p₀, D (posAnti (k := k) p₀) x = dfun D x * (max (x - p₀) 0) ^ k := by
    have h_eq : ∀ x, D (posAnti (k := k) p₀) x = dfun D x * deriv (posAnti (k := k) p₀) x := by
      exact fun x => congr_fun ( hD.repr hk ( contDiff_posAnti p₀ ) ) x;
    exact Filter.Eventually.of_forall fun x => by rw [ h_eq, deriv_posAnti hk ] ;
  have h_eq : ∀ᶠ x in nhds p₀, (max (x - p₀) 0) ^ k = D (posAnti (k := k) p₀) x / dfun D x := by
    filter_upwards [ h_eq, ( show ∀ᶠ x in 𝓝 p₀, dfun D x ≠ 0 from by exact ContinuousAt.eventually_ne ( show ContinuousAt ( dfun D ) p₀ from by exact ( contDiff_dfun hD |> ContDiff.continuous |> Continuous.continuousAt ) ) h_nonzero ) ] with x hx₁ hx₂ using by rw [ hx₁, mul_div_cancel_left₀ _ hx₂ ] ;
  have h_eq : ContDiffAt ℝ k (fun x => (max (x - p₀) 0) ^ k) p₀ := by
    refine' ContDiffAt.congr_of_eventuallyEq _ h_eq;
    exact ContDiffAt.div ( h_cont_diff.contDiffAt ) ( contDiff_dfun hD |> ContDiff.contDiffAt ) h_nonzero;
  exact not_contDiffAt_posPow hk p₀ h_eq

/-- **Main theorem.** A derivation on `Cᵏ(ℝ)` with finite `k ≥ 1` is trivial:
it vanishes on every `Cᵏ` function. -/
theorem IsDerivation.eq_zero (hD : IsDerivation k D) (hk : 1 ≤ k)
    {f : ℝ → ℝ} (hf : ContDiff ℝ k f) : D f = 0 := by
  rw [hD.repr hk hf, hD.dfun_eq_zero hk]
  funext x
  simp

end DerivationCk