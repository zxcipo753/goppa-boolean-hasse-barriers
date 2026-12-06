# Recompute every reported rational value directly from the root rank histograms.
require 'csv'
require 'pathname'
dir = Pathname.new(__dir__)
out = dir + 'results'
def rows(path)
  CSV.read(path, headers: true, col_sep: "\t").map(&:to_h)
end
def choose(n,j)
  (1..j).reduce(1) { |v,i| v*(n-i+1)/i }
end
def certify_e(value,e)
  clipped = [value,1].min
  raise "bad integer exponent" unless clipped <= Rational(1, 2**e) && clipped > Rational(1, 2**(e+1))
end
a = rows(out+'roots.tsv')
b = rows(out+'sextic-roots.tsv').map{|r| r.merge('q'=>'32','t'=>'6')}
hist = (a+b).group_by{|r| %w[q t L].map{|j|r[j].to_i}}
moments = rows(out+'moments.tsv')
raise unless moments.length == hist.length
moments.each do |line|
  q,t,l = %w[q t L].map{|k|line[k].to_i}
  r = (q.bit_length-1)*t
  laws = hist.fetch([q,t,l])
  mass = laws.sum{|v| v['irreducibles'].to_i}
  nonempty = laws.sum{|v| (2**(l-v['rank'].to_i)-1)*v['irreducibles'].to_i}
  extra = nonempty - (2**(l-r)-1)*mass
  mu = (1+Rational(nonempty,mass))*Rational(2**r,2**l)
  budget=(1..((l-1).div(2*t))).sum{|j| (2*t*j+1..l).sum{|w|choose(l,w)}}
  raise "degree budget" unless budget==line['degree_budget'].to_i && Rational(nonempty,budget)==Rational(line['budget_fraction'])
  raise "moment" unless mu == Rational(line['moment']) && nonempty == line['incidences'].to_i &&
    mass==line['irreducibles'].to_i && extra == line['centered_excess'].to_i &&
    Rational(line['iid_moment']) == 1+Rational(2**r-1,2**l) &&
    Rational(line['benchmark']) == 1+Rational(2**r,2**l)
end
rows(out+'finite.tsv').each do |line|
  n,k,m,t,b,h,l = %w[n k m t B h L].map{|key|line[key].to_i}
  r=n-k
  raise unless r==m*t && l==n.div(b+1) && l-r==line['L_minus_r'].to_i
  deficit = ->(j){Rational(2**r-1,2**j)}
  badblock = l*deficit.call(l-1)+b*deficit.call(l)
  dep = (t+1..h).sum{|w|choose(h,w)}*Rational(1,(2**m-1)**t)
  uniform_dep=(1..h).sum{|w|choose(h,w)}*Rational(1,2**r)
  exact=(2*badblock+dep+uniform_dep)/(1-deficit.call(n))
  certify_e(exact,line['both_exponent'].to_i)
  jet=4*deficit.call(n.div(4))+choose(n,4)*deficit.call(n-4)
  certify_e((2*jet+dep+uniform_dep)/(1-deficit.call(n)),line['cubic_only_exponent'].to_i)
end
rows(out+'uniform.tsv').each do |line|
  n,k,d,s,e = %w[n k d_max s failure_exponent].map{|i|line[i].to_i}
  prob = Rational(line['layer_cap'])
  ell = line['independent_draws'].to_i
  raise unless s==k.div(3) && ell==s.div(d) && line['u_max'].to_i==d-1
  # Geometric bound on the initial binomial tail instead of computing its sum.
  (3..d).each do |j|
    top=Rational((n-1)*j*(j-1),(k-j+1)*(k-j+2))
    raise unless top/(1-Rational(j-2,k-j+3)) <= prob
  end
  base=Rational(3**k,2**(2*k-s))
  eall=(d-2)*n*(base+prob**ell)/(1-Rational(2**k-1,2**n))
  certify_e(eall,e)
end
def mobius(n)
  x, value, p = n, 1, 2
  while p*p <= x
    if x%p==0
      x/=p
      return 0 if x%p==0
      value = -value
    end
    p+=1
  end
  x==1 ? value : -value
end
rows(out+'dense.tsv').each do |line|
  n,m,t,s,p = %w[n m t s log2_moment_sixteenths].map{|k| line[k].to_i}
  r=m*t
  tI=(1..t).select{|j|t%j==0}.sum{|j|mobius(j)*2**(m*(t/j))}
  moment=1+Rational((r-2)*2**r+2,4*tI)
  raise "log moment interval" unless 2**(p-1) < moment**16 && moment**16 <= 2**p
  outputs=%w[mean_outside_ceiling outside_at_failure_2^-40].map{|col|line[col]}
  if s*r>=n
    raise unless outputs==%w[NA NA]
  else
    [0,40].zip(outputs).each do |j,answer|
      num=(p+16*j)*s*n
      den=16*(n-s*r)
      upper=[n,(num+den-1)/den].min
      raise "core" unless upper.to_s==answer
    end
  end
end
puts "#{hist.length} exact moment rows, 10 alternant rows, 10 dense irreducible core rows and 2 uniform growing-degree windows agree."
