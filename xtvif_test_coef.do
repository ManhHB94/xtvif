* xtvif_test_coef.do  checks that the data transformed by xtvif reproduce the coefficients of the Stata commands
*
* The dependent variable, regressors and instruments are transformed with the functions of xtvif.ado itself.
* The OLS, 2SLS or GLS coefficients on those data are compared with e(b).
*
* A test is skipped if a command is missing (reghdfe, xtgls2, ivreg2, ftool, ranktest; xtreg, cre requires Stata 19).
* A NOTE line is a known difference.
*
local mhb_v = c(stata_version)
version `mhb_v'
clear all
set more off

* ------------------------------------------------------------------
* Load xtvif.ado from the adopath
* Mata functions in an ado-file are private; run the file as a do-file to make them callable (clear all has removed the previously loaded copy)
* ------------------------------------------------------------------
cap findfile xtvif.ado
if _rc {
	di as err "xtvif.ado is not found on the adopath; install xtvif first"
	exit 601
}
local mhb_ado `"`r(fn)'"'
di as txt `"functions taken from: `mhb_ado'"'
qui run `"`mhb_ado'"'

// requires xtvif 0.1.2 or later
tempname fh
file open `fh' using `"`mhb_ado'"', read text
file read `fh' line
file close `fh'
if !regexm(`"`macval(line)'"', "version 0\.1\.([2-9]|[1-9][0-9])") {
	di as err `"xtvif 0.1.2 or later is required; currently using: `mhb_ado'"'
	clear all
	// update xtvif version to 0.1.2
	net install xtvif, from("https://manhhb94.github.io/xtvif/") replace
	qui run `"`mhb_ado'"' 
}

// Counters
global mhb_np 0
global mhb_nf 0
global mhb_ns 0
global mhb_nk 0

qui { // create the auxiliary Mata functions

mata: // begin mata block

// Coefficients (constant first) from the transformed data: OLS, or 2SLS when there are instruments
real rowvector mhb_tcoef(string scalar yvar, string scalar xvars, string scalar zvars, string scalar touse,
	string scalar wvar, string scalar gvars, string scalar model, string scalar nsige, string scalar nsigu,
	real scalar cons, real scalar wls, string scalar nres, string scalar itn, string scalar nnest)
{
	real matrix Z, Xf, Zf, XZ, ZZ
	real colvector c, w, yt, Zy
	real scalar K, L, n, st
	string rowvector zn

	K = cols(tokens(xvars))
	L = 0
	if (zvars != "") {
		L = cols(tokens(zvars))
	}
	// columns of Z: regressors, dependent variable, instruments
	st = mhb_transform(xvars + " " + yvar, zvars, touse, wvar, gvars, model, nsige, nsigu, 0, 1e-12, 1000, 1, wls, nres, itn, nnest, Z, c, w)
	n = rows(Z)
	Xf = Z[|1, 1 \ n, K|]
	yt = Z[., K + 1]
	if (L > 0) {
		Zf = Z[|1, K + 2 \ n, K + 1 + L|]
		if (cons) {
			Xf = (c, Xf)
			Zf = (c, Zf)
		}
		ZZ = invsym(cross(Zf, w, Zf))
		XZ = cross(Xf, w, Zf)
		Zy = cross(Zf, w, yt)
		return((invsym(XZ * ZZ * XZ') * XZ * ZZ * Zy)')
	}
	if (cons) {
		Xf = (c, Xf)
	}
	return((invsym(cross(Xf, w, Xf)) * cross(Xf, w, yt))')
}

// GLS coefficients using the stored covariance matrix
real rowvector mhb_tcoef_gls(string scalar yvar, string scalar xvars, string scalar touse, string scalar wvar,
	string scalar ivar, string scalar tvar, string scalar kind, string scalar nom, string scalar nom2,
	string scalar rholist, real scalar cons)
{
	real matrix A
	real scalar n, st, m

	st = mhb_fgls_gram(xvars + " " + yvar, touse, wvar, ivar, tvar, kind, nom, nom2, rholist, cons, A, n)
	m = rows(A)
	return((invsym(A[|1, 1 \ m - 1, m - 1|]) * A[|1, m \ m - 1, m|])')
}

// OLS coefficients after the AR(1) transformation; the dependent variable is last in yx
real rowvector mhb_tcoef_ar(string scalar yx, string scalar touse, string scalar wvar, string scalar gvar,
	string scalar tvar, string scalar model, real scalar delta, string scalar nrho, string scalar nsige,
	string scalar nsigu)
{
	real matrix Xc, M
	real colvector w, y
	real scalar k

	mhb_ar1_transform(yx, touse, wvar, gvar, tvar, model, delta, nrho, nsige, nsigu, Xc, w)
	k = cols(Xc)
	M = Xc[|1, 1 \ rows(Xc), k - 1|]
	y = Xc[., k]
	return((invsym(cross(M, w, M)) * cross(M, w, y))')
}
end // end of mata block

cap program drop mhb_creport
program define mhb_creport
	args ok tag detail
	if `ok' {
		global mhb_np = $mhb_np + 1
		di as txt "  PASS  `tag'"
	}
	else {
		global mhb_nf = $mhb_nf + 1
		di as err "  FAIL  `tag'  `detail'"
	}
end

// Linear and 2SLS estimators: compare coefficients with e(b)
cap program drop mhb_cchk
program define mhb_cchk
	syntax , TAG(string) PRE(string) Y(varname) X(varlist) MODEL(string) [Z(varlist) GVARS(varlist) W(varname) ///
		BCOLS(numlist) CCOL(integer 0) SKIPCONS WLS KNOWN(string) TOL(real 1e-6)]
	tempname B T S1 S2 NR IT NN
	cap qui `pre'
	if _rc {
		global mhb_ns = $mhb_ns + 1
		di as txt "  SKIP  `tag' (`pre' failed with rc = " _rc ")"
		exit
	}
	matrix `B' = e(b)
	scalar `S1' = .
	scalar `S2' = .
	if "`model'" == "re" {
		scalar `S1' = e(sigma_e)
		scalar `S2' = e(sigma_u)
	}
	cap local hc = _b[_cons]
	local cons = (_rc == 0)
	tempvar tu
	qui gen byte `tu' = e(sample)
	local bw = ("`wls'" != "")
	local gids ""
	local j 0
	foreach g of local gvars {
		local ++j
		tempvar gg`j'
		qui egen long `gg`j'' = group(`g') if `tu'
		local gids `gids' `gg`j''
	}
	mata: st_matrix("`T'", mhb_tcoef("`y'", "`x'", "`z'", "`tu'", "`w'", "`gids'", "`model'", "`S1'", "`S2'", `cons', `bw', "`NR'", "`IT'", "`NN'"))
	local K : word count `x'
	if "`bcols'" == "" {
		numlist "1/`K'"
		local bcols `r(numlist)'
	}
	if `ccol' == 0 {
		local ccol = `K' + 1
	}
	local md 0
	forvalues j = 1/`K' {
		local pos : word `j' of `bcols'
		local off = `cons' + `j'
		local d = abs(el(`B', 1, `pos') - el(`T', 1, `off')) / max(1, abs(el(`B', 1, `pos')))
		local md = max(`md', `d')
	}
	if `cons' & "`skipcons'" == "" {
		local d = abs(el(`B', 1, `ccol') - el(`T', 1, 1)) / max(1, abs(el(`B', 1, `ccol')))
		local md = max(`md', `d')
	}
	local ok = (`md' < `tol')
	mhb_cresult `ok' `"`tag'"' "(max rel. diff = `md')" `"`known'"'
end

// FGLS: compare coefficients with e(b)
cap program drop mhb_cchkg
program define mhb_cchkg
	syntax , TAG(string) PRE(string) Y(varname) X(varlist) IVAR(varname) TVAR(varname) [W(varname) TOL(real 1e-6)]
	tempname B T OM OM2
	cap qui `pre'
	if _rc {
		global mhb_ns = $mhb_ns + 1
		di as txt "  SKIP  `tag' (`pre' failed with rc = " _rc ")"
		exit
	}
	matrix `B' = e(b)
	local rho ""
	if "`e(cmd)'" == "xtgls" {
		local kind "xtgls"
		matrix `OM' = e(Sigma)
		local rho "`e(rho)'"
	}
	else {
		local kind "`e(model)'"
		matrix `OM' = e(Omega0)
		if "`kind'" == "fegls" {
			matrix `OM2' = e(Omega)
		}
	}
	cap local hc = _b[_cons]
	local cons = (_rc == 0)
	tempvar tu
	qui gen byte `tu' = e(sample)
	mata: st_matrix("`T'", mhb_tcoef_gls("`y'", "`x'", "`tu'", "`w'", "`ivar'", "`tvar'", "`kind'", "`OM'", "`OM2'", "`rho'", `cons'))
	local K : word count `x'
	local md 0
	forvalues j = 1/`K' {
		local off = `cons' + `j'
		local d = abs(el(`B', 1, `j') - el(`T', 1, `off')) / max(1, abs(el(`B', 1, `j')))
		local md = max(`md', `d')
	}
	if `cons' {
		local d = abs(el(`B', 1, `K' + 1) - el(`T', 1, 1)) / max(1, abs(el(`B', 1, `K' + 1)))
		local md = max(`md', `d')
	}
	local ok = (`md' < `tol')
	mhb_creport `ok' `"`tag'"' "(max rel. diff = `md')"
end

// PASS, FAIL, or NOTE if it is a known difference
cap program drop mhb_cresult
program define mhb_cresult
	args ok tag detail known
	if !`ok' & "`known'" != "" {
		global mhb_nk = $mhb_nk + 1
		di as txt "  NOTE  `tag'  `detail' (`known')"
		exit
	}
	mhb_creport `ok' `"`tag'"' `"`detail'"'
end

// Build the regressors from the columns of e(b) with the functions of xtvif.
// OWNsa: variance components and panel means are computed by xtvif itself
cap program drop mhb_ceb
program define mhb_ceb
	syntax , TAG(string) PRE(string) Y(varname) MODEL(string) [IVAR(varname) OWNsa TOL(real 1e-6)]
	tempname B T S1 S2 NR IT NN KM
	cap qui `pre'
	if _rc {
		global mhb_ns = $mhb_ns + 1
		di as txt "  SKIP  `tag' (`pre' failed with rc = " _rc ")"
		exit
	}
	matrix `B' = e(b)
	local se .
	local su .
	if "`model'" == "re" {
		local se = e(sigma_e)
		local su = e(sigma_u)
	}
	scalar `S1' = `se'
	scalar `S2' = `su'
	tempvar tu
	qui gen byte `tu' = e(sample)
	local cfn : colfullnames `B'
	local i 0
	local consc 0
	local xv ""
	local pos ""
	local xitv ""
	local xitn ""
	local mean_eb ""
	foreach t of local cfn {
		local ++i
		local eqn ""
		local nm "`t'"
		local c = strpos("`t'", ":")
		if `c' > 0 {
			local eqn = substr("`t'", 1, `c' - 1)
			local nm = substr("`t'", `c' + 1, .)
		}
		if "`nm'" == "_cons" {
			local consc `i'
			continue
		}
		mhb_isomit `nm'
		if `s(omit)' {
			continue
		}
		tempvar v`i' m`i'
		mhb_fvone `nm', generate(`v`i'')
		local var "`s(var)'"
		if "`eqn'" == "xt_means" {
			qui egen double `m`i'' = mean(`var') if `tu', by(`ivar')
			local var "`m`i''"
			local mean_eb `mean_eb' `nm'
		}
		else if "`eqn'" == "xit_vars" {
			local xitv `xitv' `var'
			local xitn `xitn' `nm'
		}
		local xv `xv' `var'
		local pos `pos' `i'
	}
	local cons = (`consc' > 0)
	local gid ""
	if "`ivar'" != "" {
		tempvar gg
		qui egen long `gg' = group(`ivar') if `tu'
		local gid `gg'
	}
	if "`ownsa'" != "" {
		// the panel means kept by xtvif must match the xt_means equation
		local mv ""
		local j 0
		foreach var of local xitv {
			local ++j
			tempvar pm`j'
			qui egen double `pm`j'' = mean(`var') if `tu', by(`ivar')
			local mv `mv' `pm`j''
		}
		mata: mhb_keepmeans("`xitv'", "`mv'", "`tu'", "`KM'")
		local kept ""
		local j 0
		foreach nm of local xitn {
			local ++j
			if el(`KM', 1, `j') == 1 {
				local kept `kept' `nm'
			}
		}
		local a1 : list kept - mean_eb
		local a2 : list mean_eb - kept
		local same = ("`a1'`a2'" == "")
		mhb_creport `same' `"`tag': panel means as in e(b)"' "(only xtvif: `a1'; only e(b): `a2')"
		mata: mhb_sigma_sa("`y'", "`xv'", "", "`tu'", "`gid'", 0, "`S1'", "`S2'")
		local d = max(reldif(scalar(`S1'), `se'), reldif(scalar(`S2'), `su'))
		local ok = (`d' < `tol')
		mhb_creport `ok' `"`tag': sigma_e and sigma_u computed by xtvif"' "(max rel. diff = `d')"
	}
	mata: st_matrix("`T'", mhb_tcoef("`y'", "`xv'", "", "`tu'", "", "`gid'", "`model'", "`S1'", "`S2'", `cons', 0, "`NR'", "`IT'", "`NN'"))
	local md 0
	local j 0
	foreach p of local pos {
		local ++j
		local off = `cons' + `j'
		local d = abs(el(`B', 1, `p') - el(`T', 1, `off')) / max(1, abs(el(`B', 1, `p')))
		local md = max(`md', `d')
	}
	if `cons' {
		local d = abs(el(`B', 1, `consc') - el(`T', 1, 1)) / max(1, abs(el(`B', 1, `consc')))
		local md = max(`md', `d')
	}
	local ok = (`md' < `tol')
	mhb_creport `ok' `"`tag'"' "(max rel. diff = `md')"
end


// Stand-alone RE: compare sigmas and coefficients with the official command
cap program drop mhb_csa
program define mhb_csa
	syntax , TAG(string) PRE(string) Y(varname) X(varlist) IVAR(varname) [Z(varlist) WLS KNOWN(string) TOL(real 1e-6)]
	tempname B T S1 S2 NR IT NN
	cap qui `pre'
	if _rc {
		global mhb_ns = $mhb_ns + 1
		di as txt "  SKIP  `tag' (`pre' failed with rc = " _rc ")"
		exit
	}
	matrix `B' = e(b)
	local se = e(sigma_e)
	local su = e(sigma_u)
	tempvar tu gg
	qui gen byte `tu' = e(sample)
	qui egen long `gg' = group(`ivar') if `tu'
	local bw = ("`wls'" != "")
	mata: mhb_sigma_sa("`y'", "`x'", "`z'", "`tu'", "`gg'", `bw', "`S1'", "`S2'")
	local d = max(reldif(scalar(`S1'), `se'), reldif(scalar(`S2'), `su'))
	local ok = (`d' < `tol')
	mhb_cresult `ok' `"`tag': sigma_e and sigma_u"' "(max rel. diff = `d')" `"`known'"'
	mata: st_matrix("`T'", mhb_tcoef("`y'", "`x'", "`z'", "`tu'", "", "`gg'", "re", "`S1'", "`S2'", 1, 0, "`NR'", "`IT'", "`NN'"))
	local K : word count `x'
	local md = abs(el(`B', 1, `K' + 1) - el(`T', 1, 1)) / max(1, abs(el(`B', 1, `K' + 1)))
	forvalues j = 1/`K' {
		local dj = abs(el(`B', 1, `j') - el(`T', 1, `j' + 1)) / max(1, abs(el(`B', 1, `j')))
		local md = max(`md', `dj')
	}
	local ok = (`md' < `tol')
	mhb_cresult `ok' `"`tag': coefficients"' "(max rel. diff = `md')" `"`known'"'
end


// xtregar: AR(1) transformation, then OLS. With fe, e(b)[_cons] is the intercept divided by 1 - rho
cap program drop mhb_car
program define mhb_car
	syntax , TAG(string) PRE(string) Y(varname) X(varlist) [W(varname) TOL(real 1e-5)]
	tempname B T RHO S1 S2
	cap qui `pre'
	if _rc {
		global mhb_ns = $mhb_ns + 1
		di as txt "  SKIP  `tag' (`pre' failed with rc = " _rc ")"
		exit
	}
	matrix `B' = e(b)
	local m "`e(model)'"
	local ivar "`e(ivar)'"
	local tvar "`e(tvar)'"
	scalar `RHO' = e(rho_ar)
	scalar `S1' = e(sigma_e)
	scalar `S2' = .
	if "`m'" == "re" {
		scalar `S2' = e(sigma_u)
	}
	tempvar tu gg
	qui gen byte `tu' = e(sample)
	qui egen long `gg' = group(`ivar') if `tu'
	qui xtset
	local delta = r(tdelta)
	mata: st_matrix("`T'", mhb_tcoef_ar("`x' `y'", "`tu'", "`w'", "`gg'", "`tvar'", "`m'ar1", `delta', "`RHO'", "`S1'", "`S2'"))
	local K : word count `x'
	local b0 = el(`T', 1, 1)
	if "`m'" == "fe" {
		local b0 = `b0' / (1 - scalar(`RHO'))
	}
	local md = abs(el(`B', 1, `K' + 1) - `b0') / max(1, abs(el(`B', 1, `K' + 1)))
	forvalues j = 1/`K' {
		local d = abs(el(`B', 1, `j') - el(`T', 1, `j' + 1)) / max(1, abs(el(`B', 1, `j')))
		local md = max(`md', `d')
	}
	local ok = (`md' < `tol')
	mhb_creport `ok' `"`tag'"' "(max rel. diff = `md')"
end


// GLS-AR1 coefficients compare
cap program drop mhb_carsuite
program define mhb_carsuite
	di as txt _n "{hline 70}" _n "Coefficients, xtregar (gls(1) fe and gls(1) re)" _n "{hline 70}"
	foreach case in balanced gaps unbalanced {
		qui webuse grunfeld, clear
		if "`case'" == "gaps" {
			qui drop if inlist(year, 1943, 1944)
		}
		if "`case'" == "unbalanced" {
			qui drop if (company == 2 & year < 1940) | (company == 7 & inlist(year, 1941, 1942, 1950))
		}
		qui xtset company year
		qui bysort company (year): gen double mhb_w = mvalue[1]
		foreach m in fe re {
			foreach o in "" "rhotype(tscorr)" "rhof(0.3)" "twostep" {
				mhb_car, tag("`case': xtregar, `m' `o'") pre("xtregar invest mvalue kstock, `m' `o'") y(invest) x(mvalue kstock)
			}
		}
		mhb_car, tag("`case': xtregar [aw], fe rhotype(regress)") pre("xtregar invest mvalue kstock [aw=mhb_w], fe rhotype(regress)") ///
			y(invest) x(mvalue kstock) w(mhb_w)
	}
end

// OLS, RE, CRE, FE, BE, TWFE, MWFE, 2SLS Coefficients compare
cap program drop mhb_csuite
program define mhb_csuite
	args label
	di as txt _n "{hline 70}" _n "Coefficients, `label' panel" _n "{hline 70}"

	qui webuse abdata, clear
	if "`label'" == "balanced" {
		qui keep if year > 1977 & year < 1983
	}
	qui xtset id year
	qui bysort id (year): gen double mhb_w0 = emp[1]
	qui gen byte mhb_g3 = mod(id + year, 5)

	* ---- OLS ----
	mhb_cchk, tag("`label': regress") pre("regress n k w ys") y(n) x(k w ys) model(ols)
	mhb_cchk, tag("`label': regress [aw]") pre("regress n k w ys [aw=emp]") y(n) x(k w ys) model(ols) w(emp)
	mhb_cchk, tag("`label': regress, noconstant") pre("regress n k w ys, noconstant") y(n) x(k w ys) model(ols)

	* ---- fixed effects, random effects, between ----
	mhb_cchk, tag("`label': xtreg, fe") pre("xtreg n k w ys, fe") y(n) x(k w ys) model(fe) gvars(id)
	mhb_cchk, tag("`label': areg, absorb(id)") pre("areg n k w ys, absorb(id)") y(n) x(k w ys) model(fe) gvars(id)
	mhb_cchk, tag("`label': xtreg, fe [aw] (slopes)") pre("xtreg n k w ys [aw=mhb_w0], fe") y(n) x(k w ys) model(fe) gvars(id) w(mhb_w0) skipcons
	mhb_cchk, tag("`label': xtreg, re") pre("xtreg n k w ys, re") y(n) x(k w ys) model(re) gvars(id)
	mhb_cchk, tag("`label': xtreg, be") pre("xtreg n k w ys, be") y(n) x(k w ys) model(be) gvars(id)
	mhb_cchk, tag("`label': xtreg, be wls") pre("xtreg n k w ys, be wls") y(n) x(k w ys) model(be) gvars(id) wls
	mhb_csa, tag("`label': xtreg, re, variance components of xtvif") pre("xtreg n k w ys, re") y(n) x(k w ys) ivar(id)
	mhb_csa, tag("`label': xtreg, re with a time-invariant regressor") pre("xtreg n k w ys ind, re") y(n) x(k w ys ind) ivar(id)
	mhb_csa, tag("`label': xtreg, re sa, wls variance components") pre("xtreg n k w ys, re sa") y(n) x(k w ys) ivar(id) wls

	* ---- two-way and multi-way fixed effects (constant not compared) ----
	mhb_cchk, tag("`label': xtreg, fe absorb(year)") pre("xtreg n k w ys, fe absorb(year)") y(n) x(k w ys) model(twfe) gvars(id year) skipcons tol(1e-5)
	cap which reghdfe
	if _rc == 0 {
		mhb_cchk, tag("`label': reghdfe, absorb(id year)") pre("reghdfe n k w ys, absorb(id year)") y(n) x(k w ys) model(twfe) gvars(id year) skipcons tol(1e-5)
		mhb_cchk, tag("`label': reghdfe, absorb(id year g3)") pre("reghdfe n k w ys, absorb(id year mhb_g3)") y(n) x(k w ys) model(mwfe) gvars(id year mhb_g3) skipcons tol(1e-5)
	}

	* ---- CRE: use the sigmas from e(), then those computed by xtvif itself ----
	mhb_ceb, tag("`label': xtreg, cre") pre("xtreg n k w ys ind i.year, cre") y(n) model(re) ivar(id)
	mhb_ceb, tag("`label': xtreg, cre, stand-alone functions") pre("xtreg n k w ys ind i.year, cre") y(n) model(re) ivar(id) ownsa

	* ---- factor variables, time-series operators, first differences ----
	qui gen byte mhb_g4 = mod(id, 2)
	mhb_ceb, tag("`label': regress with i.year") pre("regress n k w i.year") y(n) model(ols)
	mhb_ceb, tag("`label': regress with i.g3#c.k") pre("regress n w i.mhb_g3#c.k") y(n) model(ols)
	mhb_ceb, tag("`label': regress with i.g3##i.g4") pre("regress n i.mhb_g3##i.mhb_g4 w") y(n) model(ols)
	mhb_ceb, tag("`label': regress with L.n") pre("regress n L.n k w") y(n) model(ols)
	tempvar dn
	mhb_fvone D.n, generate(`dn')
	mhb_ceb, tag("`label': fd (regress of the differences, noconstant)") pre("regress D.n D.k D.w D.ys, noconstant") y(`dn') model(ols)

	* ---- two-stage least squares ----
	mhb_cchk, tag("`label': ivregress 2sls") pre("ivregress 2sls n k (w = ys emp)") y(n) x(w k) z(k ys emp) model(ols)
	mhb_cchk, tag("`label': ivregress 2sls [aw]") pre("ivregress 2sls n k (w = ys emp) [aw=emp]") y(n) x(w k) z(k ys emp) model(ols) w(emp)
	mhb_cchk, tag("`label': ivregress 2sls, noconstant") pre("ivregress 2sls n k (w = ys emp), noconstant") y(n) x(w k) z(k ys emp) model(ols)
	mhb_cchk, tag("`label': xtivreg, fe") pre("xtivreg n k (w = ys emp), fe") y(n) x(w k) z(k ys emp) model(fe) gvars(id)
	mhb_cchk, tag("`label': xtivreg, re") pre("xtivreg n k (w = ys emp), re") y(n) x(w k) z(k ys emp) model(re) gvars(id)
	local kopt ""
	if "`label'" == "unbalanced" {
		local kopt "known(known: unbalanced panel, without wls sigma_u differs from xtivreg)"
	}
	mhb_csa, tag("`label': xtivreg, re, variance components of xtvif") pre("xtivreg n k (w = ys emp), re") ///
		y(n) x(w k) z(k ys emp) ivar(id) `kopt'
	mhb_csa, tag("`label': xtivreg, re, wls variance components of xtvif") pre("xtivreg n k (w = ys emp), re") ///
		y(n) x(w k) z(k ys emp) ivar(id) wls
	mhb_cchk, tag("`label': xtivreg, be") pre("xtivreg n k (w = ys emp), be") y(n) x(w k) z(k ys emp) model(be) gvars(id)
	foreach v in n w k ys emp {
		qui gen double mhb_d_`v' = D.`v'
	}
	mhb_cchk, tag("`label': xtivreg, fd") pre("xtivreg n k (w = ys emp), fd") y(mhb_d_n) x(mhb_d_w mhb_d_k) z(mhb_d_k mhb_d_ys mhb_d_emp) model(ols)
	mhb_cchk, tag("`label': ivregress 2sls, absorb(id year)") pre("ivregress 2sls n k (w = ys emp), absorb(id year)") y(n) x(w k) z(k ys emp) model(twfe) gvars(id year) skipcons tol(1e-5)
end

// GLS coefficients compare
cap program drop mhb_cgls
program define mhb_cgls
	di as txt _n "{hline 70}" _n "Coefficients, FGLS" _n "{hline 70}"
	di as txt "  (xtgls: e(rho) is read as a string, so the tolerance is 1e-4)"

	qui webuse invest2, clear
	qui xtset company time
	mhb_cchkg, tag("xtgls panels(hetero) corr(ar1), noconstant") pre("xtgls invest market stock, panels(hetero) corr(ar1) noconstant") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls corr(ar1)") pre("xtgls invest market stock, corr(ar1)") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls panels(hetero) corr(ar1)") pre("xtgls invest market stock, panels(hetero) corr(ar1)") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls panels(correlated) corr(ar1)") pre("xtgls invest market stock, panels(correlated) corr(ar1)") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls corr(psar1)") pre("xtgls invest market stock, corr(psar1)") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls panels(hetero) corr(psar1)") pre("xtgls invest market stock, panels(hetero) corr(psar1)") y(invest) x(market stock) ivar(company) tvar(time) tol(1e-4)
	mhb_cchkg, tag("xtgls panels(hetero)") pre("xtgls invest market stock, panels(hetero)") y(invest) x(market stock) ivar(company) tvar(time)
	mhb_cchkg, tag("xtgls panels(correlated)") pre("xtgls invest market stock, panels(correlated)") y(invest) x(market stock) ivar(company) tvar(time)

	cap which xtgls2
	if _rc {
		di as txt "  SKIP  xtgls2 tests (xtgls2 is not installed)"
		exit
	}
	foreach label in balanced unbalanced {
		qui webuse abdata, clear
		if "`label'" == "balanced" {
			qui keep if year > 1977 & year < 1983
		}
		qui xtset id year
		qui bysort id (year): gen double mhb_wg = ys[1]
		foreach v in n w k ys {
			qui gen double mhb_d_`v' = D.`v'
		}
		foreach c in "" "cov(ar1)" {
			foreach m in pgls regls fegls {
				mhb_cchkg, tag("xtgls2 `m' `c', `label'") pre("xtgls2 n w k ys, `m' `c'") y(n) x(w k ys) ivar(id) tvar(year)
			}
			mhb_cchkg, tag("xtgls2 fdgls `c', `label'") pre("xtgls2 n w k ys, fdgls `c'") y(mhb_d_n) x(mhb_d_w mhb_d_k mhb_d_ys) ivar(id) tvar(year)
		}
		mhb_cchkg, tag("xtgls2 pgls [aw], `label'") pre("xtgls2 n w k ys [aw=mhb_wg], pgls") y(n) x(w k ys) ivar(id) tvar(year) w(mhb_wg)
		mhb_cchkg, tag("xtgls2 fegls [aw], `label'") pre("xtgls2 n w k ys [aw=mhb_wg], fegls") y(n) x(w k ys) ivar(id) tvar(year) w(mhb_wg)
	}
end

} // end of qui

mhb_csuite balanced
mhb_csuite unbalanced
mhb_cgls
mhb_carsuite

di as txt _n "{hline 70}"
di as txt "passed: $mhb_np   failed: $mhb_nf   skipped: $mhb_ns   known differences: $mhb_nk"
di as txt "{hline 70}"
local nf = $mhb_nf
macro drop mhb_np mhb_nf mhb_ns mhb_nk
if `nf' > 0 {
	exit 9
}
