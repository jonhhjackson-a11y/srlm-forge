t 1
task tf(p: (int, int)) returns (q: (int, int))
  ensures q == sf(p)
spec fun sf(a: (int, int)): (int, int) = a
{
  q := p;
}
